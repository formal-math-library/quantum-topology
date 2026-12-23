/-
Extensions between objects in one degree of a derived category.
-/
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Extensions between objects concentrated in degree zero

The middle of a distinguished triangle whose ends are objects of the abelian category in degree zero
is the middle of a short exact sequence of the abelian category.  So two such middles, neither of
them the sum of the two ends, are isomorphic if all nonsplit extensions of the abelian category
are, as in the proof of the third Reidemeister move of Cautis and Kamnitzer.

## Main results

* `DerivedCategory.exists_shortExact_of_distTriang`
* `DerivedCategory.nonempty_iso_of_nonsplit`
-/

universe w v u

open CategoryTheory Category Limits Pretriangulated DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace DerivedCategory

/-- An extension of objects in degree zero is one in the abelian category. -/
theorem exists_shortExact_of_distTriang {M N : C} {E : DerivedCategory C}
    {f : (singleFunctor C 0).obj M ⟶ E} {g : E ⟶ (singleFunctor C 0).obj N}
    {h : (singleFunctor C 0).obj N ⟶ ((singleFunctor C 0).obj M)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory C)) :
    ∃ (X : C) (a : M ⟶ X) (b : X ⟶ N) (hab : a ≫ b = 0),
      (ShortComplex.mk a b hab).ShortExact ∧ Nonempty (E ≅ (singleFunctor C 0).obj X) := by
  have hz : ∀ (K : C) (i : ℤ), i ≠ 0 →
      IsZero ((homologyFunctor C i).obj ((singleFunctor C 0).obj K)) := fun K i hi =>
    hi.lt_or_gt.elim (fun h => isZero_of_isGE _ 0 i h) (fun h => isZero_of_isLE _ 0 i h)
  have hE : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor C i).obj E) := fun i hi =>
    (HomologySequence.exact₂ _ hT i).isZero_X₂ ((hz M i hi).eq_of_src _ _)
      ((hz N i hi).eq_of_tgt _ _)
  have : E.IsGE 0 := (isGE_iff E 0).2 fun i hi => hE i hi.ne
  have : E.IsLE 0 := (isLE_iff E 0).2 fun i hi => hE i hi.ne'
  obtain ⟨X, ⟨e⟩⟩ := E.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  obtain ⟨a, ha⟩ := (singleFunctor C 0).map_surjective (f ≫ e.hom)
  obtain ⟨b, hb⟩ := (singleFunctor C 0).map_surjective (e.inv ≫ g)
  have hT' : Triangle.mk ((singleFunctor C 0).map a) ((singleFunctor C 0).map b) h ∈
      distTriang (DerivedCategory C) := by
    refine isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_)
    · change (singleFunctor C 0).map a ≫ e.inv = 𝟙 _ ≫ f
      simp [ha]
    · change (singleFunctor C 0).map b ≫ 𝟙 _ = e.inv ≫ g
      simp [hb]
    · change h ≫ (𝟙 ((singleFunctor C 0).obj M))⟦(1 : ℤ)⟧' = 𝟙 _ ≫ h
      simp
  have hab : a ≫ b = 0 := (singleFunctor C 0).map_injective <| by
    rw [Functor.map_comp, Functor.map_zero]
    exact comp_distTriang_mor_zero₁₂ _ hT'
  let φ := singleFunctorCompHomologyFunctorIso C (0 : ℤ)
  have hex : (ShortComplex.mk a b hab).Exact :=
    (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (φ.app M) (φ.app X) (φ.app N)
      (φ.hom.naturality a).symm (φ.hom.naturality b).symm)).1 (HomologySequence.exact₂ _ hT' 0)
  have hma : Mono ((homologyFunctor C 0).map ((singleFunctor C 0).map a)) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ hT' (-1) 0).2
      ((hz N (-1) (by omega)).eq_of_src _ _)
  have heb : Epi ((homologyFunctor C 0).map ((singleFunctor C 0).map b)) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ hT' 0 1).2
      ((hz M 1 (by omega)).eq_of_tgt _ _)
  have hmono : Mono a := by
    rw [show a = φ.inv.app M ≫ (singleFunctor C 0 ⋙ homologyFunctor C 0).map a ≫ φ.hom.app X from
      (NatIso.naturality_1 φ a).symm]
    exact mono_comp' inferInstance (mono_comp' hma inferInstance)
  have hepi : Epi b := by
    rw [show b = φ.inv.app X ≫ (singleFunctor C 0 ⋙ homologyFunctor C 0).map b ≫ φ.hom.app N from
      (NatIso.naturality_1 φ b).symm]
    exact epi_comp' inferInstance (epi_comp' heb inferInstance)
  exact ⟨X, a, b, hab, ShortComplex.ShortExact.mk' hex hmono hepi, ⟨e⟩⟩

/-- **Nonsplit extensions in degree zero are isomorphic** if those of the abelian category are. -/
theorem nonempty_iso_of_nonsplit {M N : C}
    (H : ∀ S S' : ShortComplex C, S.ShortExact → S'.ShortExact → (S.X₁ ≅ M) → (S.X₃ ≅ N) →
      (S'.X₁ ≅ M) → (S'.X₃ ≅ N) → IsEmpty S.Splitting → IsEmpty S'.Splitting →
        Nonempty (S.X₂ ≅ S'.X₂))
    {E E' : DerivedCategory C}
    {f : (singleFunctor C 0).obj M ⟶ E} {g : E ⟶ (singleFunctor C 0).obj N}
    {h : (singleFunctor C 0).obj N ⟶ ((singleFunctor C 0).obj M)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory C))
    {f' : (singleFunctor C 0).obj M ⟶ E'} {g' : E' ⟶ (singleFunctor C 0).obj N}
    {h' : (singleFunctor C 0).obj N ⟶ ((singleFunctor C 0).obj M)⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk f' g' h' ∈ distTriang (DerivedCategory C))
    (hE : IsEmpty (E ≅ (singleFunctor C 0).obj M ⊞ (singleFunctor C 0).obj N))
    (hE' : IsEmpty (E' ≅ (singleFunctor C 0).obj M ⊞ (singleFunctor C 0).obj N)) :
    Nonempty (E ≅ E') := by
  obtain ⟨X, a, b, hab, hS, ⟨e⟩⟩ := exists_shortExact_of_distTriang hT
  obtain ⟨X', a', b', hab', hS', ⟨e'⟩⟩ := exists_shortExact_of_distTriang hT'
  have hsplit : ∀ {Y : DerivedCategory C} {S : ShortComplex C}, S.Splitting →
      (Y ≅ (singleFunctor C 0).obj S.X₂) →
        Nonempty (Y ≅ (singleFunctor C 0).obj S.X₁ ⊞ (singleFunctor C 0).obj S.X₃) :=
    fun s i => ⟨i ≪≫ (s.map (singleFunctor C 0)).isoBinaryBiproduct⟩
  obtain ⟨i⟩ := H _ _ hS hS' (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ⟨fun s => hE.elim (hsplit s e).some⟩ ⟨fun s => hE'.elim (hsplit s e').some⟩
  exact ⟨e ≪≫ (singleFunctor C 0).mapIso i ≪≫ e'.symm⟩

end DerivedCategory
