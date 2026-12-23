import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.EtaleLift.PushTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothHorns
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationEtale
import Canon.Lemmas.DerivedGeometry.Sieves.BaseChange
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Cobase change of étale faithfully flat maps of animated algebras

When semifree dg algebras model the animated algebras, an étale faithfully flat map is modelled by
a flat cell extension.  Its cobase change along any map is again étale and faithfully flat, and it
is a weak pushout in the homotopy category.

## Main results

* `DerivedGeometry.CellExtension.exists_incl_comp_eq`: maps out of an extension move along
  homotopies of their restrictions.
* `DerivedGeometry.exists_isEtale_cobaseChange`: the cobase change.
* `DerivedGeometry.exists_sieve_etale_baseChange`: base change of the sieves of such maps.
-/

universe u

open CategoryTheory Limits Simplicial Opposite CoherentNerve InfinityCat InfinityCat.LeftLocalization
  SimplicialCategory CommDGAlgCat HomotopicalAlgebra SSet.modelCategoryQuillen

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A property of maps of rings respecting isomorphisms reads the same on both forms of `H₀`. -/
theorem mapZeroHomology_iff_homologyZeroMap {k : Type u} [CommRing k]
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) :
    P (mapZeroHomology f).toRingHom ↔
      P (R := A.homologyZero) (S := B.homologyZero) (homologyZeroMap f) :=
  hP.iff_of_square (R' := A.homologyZero) (S' := B.homologyZero) (zeroClassEquiv A)
    (zeroClassEquiv B) fun r => by
      rw [mapZeroHomology_eq_zeroHomologyMap]
      exact zeroClassEquiv_zeroHomologyMap f r

namespace CellExtension

variable {R W : (semifreeAlgebras k).Obj} (E : CellExtension R.1)

/-- **A map out of an extension whose restriction is homotopic to `h` can be replaced by one
restricting to `h`.** -/
theorem exists_incl_comp_eq (F : E.total ⟶ W.1) (h : R.1 ⟶ W.1)
    (hF : classOfHom (homOfMap (X := R) (Y := W) (E.incl ≫ F)) =
      classOfHom (homOfMap (X := R) (Y := W) h)) :
    ∃ F' : E.total ⟶ W.1, E.incl ≫ F' = h := by
  let T : (semifreeAlgebras k).Obj := semifreeTotal E
  obtain ⟨r, hr₁, hr₀⟩ := (homMk_edgeOfHom_eq_iff _ _).1 hF.symm
  let p : sHom T W ⟶ sHom R W := sPrecomp (homOfMap (X := R) (Y := T) E.incl) W
  have : Fibration p := by
    rw [show p = mapsPrecomp W.1 E.incl from sPrecomp_homOfMap (X := R) (Y := T) E.incl W]
    exact E.fibration_mapsPrecomp_incl (eq_zero_of_isSemifree_of_neg R.2) W.1
  have hp : SSet.leftFibrations p := fun _ _ _ h => by
    cases h
    exact SSet.anodyneExtensions.horn_ι _ p ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
  have hpF : ∀ G : E.total ⟶ W.1, p.app _ (homEquiv' T W (homOfMap G)) =
      homEquiv' R W (homOfMap (E.incl ≫ G)) := fun G =>
    (sComp_constSimplex_homEquiv' (homOfMap (X := R) (Y := T) E.incl)
      (homOfMap (X := T) (Y := W) G)).trans
        (congrArg (homEquiv' R W) (homOfMap_comp (Y := T) E.incl G).symm)
  obtain ⟨e, -, he⟩ := SSet.leftFibrations.exists_lift_edge hp (homEquiv' T W (homOfMap F)) r (hr₁.trans (hpF F).symm)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : T ⟶ W, homEquiv' T W ψ = (sHom T W).δ 0 e := ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨F', rfl⟩ := exists_homOfMap_eq ψ
  refine ⟨F', ?_⟩
  have := (hpF F').symm.trans ((congrArg (p.app _) hψ).trans
    ((SSet.δ_naturality_apply p 0 e).symm.trans ((congrArg _ he).trans hr₀)))
  have h' := congrArg underlyingAlgMap ((homEquiv' R W).injective this)
  rwa [underlyingAlgMap_homOfMap, underlyingAlgMap_homOfMap] at h'

end CellExtension

variable (hE : InfinityCat.IsEquivalence (toAnimated k))
include hE

/-- Every map out of an algebra with a model is modelled by a cell extension. -/
theorem exists_modelledMap_incl {a b : (animatedAlgebras k) _⦋0⦌} (α : SSet.Edge a b)
    {X : (semifreeAlgebras k).Obj}
    (x : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) a ≅
      modelled X) :
    ∃ (E : CellExtension X.1) (y : HomotopyCategory.mk b ≅ modelled E.semifreeTotal),
      edgeClass α ≫ y.hom = x.hom ≫ modelledMap (X := X) (Y := E.semifreeTotal) E.incl := by
  obtain ⟨Y, ⟨y⟩⟩ := exists_model hE b
  obtain ⟨φ, hφ⟩ := exists_modelledMap_eq hE (x.inv ≫ edgeClass α ≫ y.hom)
  obtain ⟨E, q, hq, -, -, hqi⟩ := CellExtension.exists_semifree_factorization φ
  let T : (semifreeAlgebras k).Obj := E.semifreeTotal
  have : IsIso (classOfHom (homOfMap (X := T) (Y := Y) q)) := by
    have := quasicategory_dgAlgebra k
    exact (isInvertibleEdge_iff_isIso_class (edgeOfHom T Y (homOfMap q))).1 hqi
  refine ⟨E, y ≪≫ (asIso (modelledMap (X := T) (Y := Y) q)).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, ← Category.assoc, IsIso.comp_inv_eq,
    Category.assoc, ← modelledMap_comp, hq, hφ, Iso.hom_inv_id_assoc]

/-- An étale faithfully flat map is modelled by a cell extension that is flat, étale and faithfully
flat on homology. -/
theorem exists_model_extension {a b : (animatedAlgebras k) _⦋0⦌} (α : SSet.Edge a b)
    {X : (semifreeAlgebras k).Obj}
    (x : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) a ≅
      modelled X)
    (hα : animatedAlgebras.IsEtale α.edge) (hα' : animatedAlgebras.IsFaithfullyFlat α.edge) :
    ∃ (E : CellExtension X.1) (y : HomotopyCategory.mk b ≅ modelled E.semifreeTotal),
      edgeClass α ≫ y.hom = x.hom ≫ modelledMap (X := X) (Y := E.semifreeTotal) E.incl ∧
        IsFlatMap E.incl ∧ (homologyZeroMap E.incl).Etale ∧
          (homologyZeroMap E.incl).FaithfullyFlat := by
  obtain ⟨E, y, hy⟩ := exists_modelledMap_incl hE α x
  obtain ⟨hflat, het⟩ := (isEtale_iff_of_modelledMap α x y E.incl hy).1 hα
  exact ⟨E, y, hy, hflat, het, ((isFaithfullyFlat_iff_of_modelledMap α x y E.incl hy).1 hα').1⟩

omit hE in
/-- **The cobase change of a flat extension that is étale and faithfully flat on `H₀` is one.** -/
theorem CellExtension.isFlatMap_and_etale_push {X Z : (semifreeAlgebras k).Obj}
    (E : CellExtension X.1) (ψ : X.1 ⟶ Z.1) (hflat : IsFlatMap E.incl)
    (het : (homologyZeroMap E.incl).Etale) (hff : (homologyZeroMap E.incl).FaithfullyFlat) :
    IsFlatMap (E.push ψ).incl ∧ (homologyZeroMap (E.push ψ).incl).Etale ∧
      (homologyZeroMap (E.push ψ).incl).FaithfullyFlat := by
  obtain ⟨GX⟩ := FreeGenerators.nonempty_of_isSemifree X.2
  obtain ⟨GZ⟩ := FreeGenerators.nonempty_of_isSemifree Z.2
  obtain ⟨GT⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_total E X.2)
  obtain ⟨GP⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_total (E.push ψ) Z.2)
  have hsmooth : (mapZeroHomology E.incl).toRingHom.Smooth :=
    (mapZeroHomology_iff_homologyZeroMap RingHom.Smooth.respectsIso E.incl).2
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 het).2
  refine ⟨(E.isFlatMap_and_smooth_push ψ X.2 Z.2 hflat hsmooth).1, ?_, ?_⟩
  · exact (mapZeroHomology_iff_homologyZeroMap RingHom.Etale.respectsIso (E.push ψ).incl).1
      (mapZeroHomology_push_of_stableUnderBaseChange ψ RingHom.Etale.isStableUnderBaseChange
        RingHom.Etale.respectsIso GX GZ GT GP
        ((mapZeroHomology_iff_homologyZeroMap RingHom.Etale.respectsIso E.incl).2 het))
  · exact (mapZeroHomology_iff_homologyZeroMap RingHom.FaithfullyFlat.respectsIso
      (E.push ψ).incl).1
      (mapZeroHomology_push_of_stableUnderBaseChange ψ RingHom.FaithfullyFlat.isStableUnderBaseChange
        RingHom.FaithfullyFlat.respectsIso GX GZ GT GP
        ((mapZeroHomology_iff_homologyZeroMap RingHom.FaithfullyFlat.respectsIso E.incl).2 hff))

/-- **The cobase change of an extension is a weak pushout of models.** -/
theorem exists_modelled_desc {X Z : (semifreeAlgebras k).Obj} (E : CellExtension X.1)
    (ψ : X.1 ⟶ Z.1)
    {w : ((SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})).HomotopyCategory}
    (g : modelled Z ⟶ w) (f : modelled E.semifreeTotal ⟶ w)
    (h : modelledMap (X := X) (Y := E.semifreeTotal) E.incl ≫ f = modelledMap ψ ≫ g) :
    ∃ δ, modelledMap (X := Z) (Y := (E.push ψ).semifreeTotal) (E.push ψ).incl ≫ δ = g := by
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hE
  obtain ⟨e, rfl⟩ := HomotopyCategory.mk_surjective w
  obtain ⟨W, ⟨w⟩⟩ := exists_model hE e
  obtain ⟨F, hF⟩ := exists_modelledMap_eq hE (f ≫ w.hom)
  obtain ⟨G, hG⟩ := exists_modelledMap_eq hE (g ≫ w.hom)
  obtain ⟨F', hF'⟩ := E.exists_incl_comp_eq F (ψ ≫ G) ((hoToAnimated k).map_injective (by
    change modelledMap (X := X) (Y := W) (E.incl ≫ F) = modelledMap (X := X) (Y := W) (ψ ≫ G)
    rw [modelledMap_comp (Y := E.semifreeTotal), modelledMap_comp (Y := Z), hF, hG, reassoc_of% h]))
  refine ⟨modelledMap (X := (E.push ψ).semifreeTotal) (Y := W) (E.pushDesc ψ G F' hF') ≫ w.inv, ?_⟩
  rw [← Category.assoc, ← modelledMap_comp, E.incl_pushDesc, hG, Category.assoc, w.hom_inv_id,
    Category.comp_id]

/-- **Étale faithfully flat maps have cobase changes along all maps**: for maps `α : a → b`, with
`α` étale and faithfully flat, and `γ : a → c` there is an étale faithfully flat `α' : c → d`
closing the square in the homotopy category, through which factors every map out of `c` whose
composite with `γ` factors through `α`. -/
theorem exists_isEtale_cobaseChange {a b c : (animatedAlgebras k) _⦋0⦌} (α : SSet.Edge a b)
    (γ : SSet.Edge a c) (hα : animatedAlgebras.IsEtale α.edge)
    (hα' : animatedAlgebras.IsFaithfullyFlat α.edge) :
    ∃ (d : (animatedAlgebras k) _⦋0⦌) (α' : SSet.Edge c d),
      animatedAlgebras.IsEtale α'.edge ∧ animatedAlgebras.IsFaithfullyFlat α'.edge ∧
        (∃ β, edgeClass α ≫ β = edgeClass γ ≫ edgeClass α') ∧
        ∀ (e : (animatedAlgebras k) _⦋0⦌)
          (g : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
            c ⟶ HomotopyCategory.mk e) (f),
          edgeClass α ≫ f = edgeClass γ ≫ g → ∃ δ, edgeClass α' ≫ δ = g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨X, ⟨x⟩⟩ := exists_model hE a
  obtain ⟨E, y, hy, hflat, het, hff⟩ := exists_model_extension hE α x hα hα'
  obtain ⟨Z, ⟨z⟩⟩ := exists_model hE c
  obtain ⟨ψ, hψ⟩ := exists_modelledMap_eq hE (x.inv ≫ edgeClass γ ≫ z.hom)
  obtain ⟨hflat', het', hff'⟩ := E.isFlatMap_and_etale_push ψ hflat het hff
  let P : (semifreeAlgebras k).Obj := (E.push ψ).semifreeTotal (B := Z)
  obtain ⟨d, hd⟩ := HomotopyCategory.mk_surjective (modelled P)
  obtain ⟨α', hα''⟩ := TwoCells.exists_homMk_eq
    (z.hom ≫ modelledMap (X := Z) (Y := P) (E.push ψ).incl ≫ eqToHom hd.symm)
  have hα₂ : edgeClass α' = _ := hα''
  have hc : edgeClass α' ≫ eqToHom hd =
      z.hom ≫ modelledMap (X := Z) (Y := P) (E.push ψ).incl := by
    rw [hα₂, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  refine ⟨d, α', (isEtale_iff_of_modelledMap α' z (eqToIso hd) _ hc).2 ⟨hflat', het'⟩,
    (isFaithfullyFlat_iff_of_modelledMap α' z (eqToIso hd) _ hc).2 ⟨hff', hflat'.2⟩,
    ⟨y.hom ≫ modelledMap (X := E.semifreeTotal) (Y := P) (E.pushHom ψ) ≫ eqToHom hd.symm, ?_⟩,
    fun e g f hfg => ?_⟩
  · rw [← Category.assoc, hy, Category.assoc, ← Category.assoc (modelledMap _),
      ← modelledMap_comp, E.incl_pushHom ψ, modelledMap_comp (Y := Z), hψ, hα₂]
    simp
  obtain ⟨δ, hδ⟩ := exists_modelled_desc hE E ψ (z.inv ≫ g) (y.inv ≫ f) (by
    rw [hψ, (Iso.eq_inv_comp x).2 hy.symm]
    simp [hfg])
  refine ⟨eqToHom hd ≫ δ, ?_⟩
  rw [← Category.assoc, hc, Category.assoc, hδ, Iso.hom_inv_id_assoc]

/-- **Sieves of étale faithfully flat arrows are stable under base change.** Along any arrow
`z` out of `b` the sieve of such an arrow `v` out of `b` pulls back to that of one out of the end
of `z`. -/
theorem exists_sieve_etale_baseChange {b : (animatedAlgebras k) _⦋0⦌} (v : (slice b) _⦋0⦌)
    (hv : animatedAlgebras.IsEtale (sliceEdge v).edge)
    (hv' : animatedAlgebras.IsFaithfullyFlat (sliceEdge v).edge) (z : (slice b) _⦋0⦌) :
    ∃ v₁ : (slice ((sliceEnd b).app _ z)) _⦋0⦌,
      animatedAlgebras.IsEtale (sliceEdge v₁).edge ∧
        animatedAlgebras.IsFaithfullyFlat (sliceEdge v₁).edge ∧
        (sieve fun _ : Unit => v₁).preimage (sliceMap (sliceEnd b) z) =
          (sieve fun _ : Unit => v).preimage (sliceEnd z) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨d, α', h₁, h₂, hw, hdesc⟩ := exists_isEtale_cobaseChange hE (sliceEdge v) (sliceEdge z)
    hv hv'
  obtain ⟨v₁, rfl, he⟩ := exists_sliceEdge_eq α'
  obtain rfl : α' = sliceEdge v₁ := SSet.Edge.ext he.symm
  exact ⟨v₁, h₁, h₂, preimage_sliceMap_sieve (fun _ : Unit => v) z (fun _ => v₁) (fun _ => hw)
    fun _ e γ β h => hdesc e γ β h⟩

end DerivedGeometry

end
