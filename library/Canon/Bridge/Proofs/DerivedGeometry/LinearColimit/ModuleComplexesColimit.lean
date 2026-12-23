import Canon.Bridge.Proofs.DerivedGeometry.LinearColimit.SiftedColimit
import Canon.Bridge.Proofs.DerivedGeometry.ModuleComplexCoproducts
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyOperations
import Canon.Bridge.Proofs.InfinityCat.Presheaves.MapsOutUniversal
import Canon.Bridge.Proofs.InfinityCat.Sifted.Restriction
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.VariablesEdge
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Pushforward
import Canon.Lemmas.DerivedGeometry.LinearColimit.MapsFromModule
import Canon.Lemmas.DerivedGeometry.LinearColimit.ModuleComplexesNerve
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.Proofs.ConservativeRestriction
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowEquivalence
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Sifted colimits of modules under maps out of a module

The maps out of the complex of a module are corepresented by it among the connective complexes,
and the colimit of a diagram of modules there is its normalised complex.  So they carry colimits
of small sifted diagrams of modules over polynomial algebras to colimits, as they do for the
strict cocones of the normalised complexes.

See more: Lurie, *Higher algebra*, Propositions 1.3.3.2 and 7.1.4.11.

## Main results

* `DerivedGeometry.exists_isUniversalArrow_mapsFromModule`
* `DerivedGeometry.isColimitCocone_comp_mapsFromModule`
* `DerivedGeometry.exists_isColimitCocone_comp_variablesModule`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SimplicialCategory SSet InfinityCat
open InfinityCat.FunctorNerve (smallNerve)

noncomputable section

namespace DerivedGeometry

/-- A universal arrow of a composite with two isomorphisms and a full inclusion. -/
theorem exists_isUniversalArrow_comp_iso_fullSubcomplex {U M N W : SSet.{u}} [Quasicategory M]
    [Quasicategory W] {P : Set (M _⦋0⦌)} (e : U ≅ (InfinityCat.fullSubcomplex M P : SSet.{u}))
    (T : N ≅ M) (F : N ⟶ W) {w : W _⦋0⦌} {v₀ : N _⦋0⦌} {η : Edge w (F.app _ v₀)}
    (hη : IsUniversalArrow F η) {v : U _⦋0⦌}
    (hv : (e.hom ≫ (InfinityCat.fullSubcomplex M P).ι).app _ v = T.hom.app _ v₀) :
    ∃ θ : Edge w ((e.hom ≫ (InfinityCat.fullSubcomplex M P).ι ≫ T.inv ≫ F).app _ v),
      IsUniversalArrow (e.hom ≫ (InfinityCat.fullSubcomplex M P).ι ≫ T.inv ≫ F) θ := by
  let ι := (InfinityCat.fullSubcomplex M P).ι
  have := InfinityCat.quasicategory_fullSubcomplex (X := M) P
  have := quasicategory_of_iso T.symm
  have := quasicategory_of_iso e.symm
  let η₁ : Edge w ((T.inv ≫ F).app _ (T.hom.app _ v₀)) :=
    η.ofEq rfl (congrArg (F.app _) (T.hom_inv_id_app_apply _ v₀)).symm
  have h₁ : IsUniversalArrow (T.inv ≫ F) η₁ :=
    IsUniversalArrow.of_isEquivalence_comp (isEquivalence_of_isIso T.hom) (e := η₁)
      (hη.of_eq (T.hom_inv_id_assoc _) rfl rfl)
  let x := e.hom.app _ v
  let η₂ : Edge w ((ι ≫ T.inv ≫ F).app _ x) :=
    η₁.ofEq rfl (congrArg ((T.inv ≫ F).app _) hv).symm
  have h₂ : IsUniversalArrow (ι ≫ T.inv ≫ F) η₂ :=
    (h₁.of_eq rfl hv rfl :
      IsUniversalArrow (T.inv ≫ F) (d := ι.app _ x) η₂).comp_fullSubcomplex_ι
  let G := e.hom ≫ ι ≫ T.inv ≫ F
  have hc : e.inv ≫ G = ι ≫ T.inv ≫ F := e.inv_hom_id_assoc _
  let η₃ : Edge w (G.app _ (e.inv.app _ x)) :=
    η₂.ofEq rfl (congrArg (fun H => H.app (op ⦋0⦌) x) hc).symm
  have h₃ : IsUniversalArrow G η₃ :=
    IsUniversalArrow.of_isEquivalence_comp (isEquivalence_of_isIso e.inv) (e := η₃)
      (h₂.of_eq hc rfl rfl)
  have hd : v = e.inv.app _ x := (Iso.hom_inv_id_app_apply e _ v).symm
  exact ⟨η₃.ofEq rfl (congrArg (G.app _) hd).symm, h₃.of_eq rfl hd rfl⟩

variable {k : Type u} [Field k]

/-- The object of the modules at the complex of a module. -/
theorem connectiveToModules_moduleComplexes_vertex (V : ModuleCat.{u} k) :
    (connectiveToModules k).app _ ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm V)) =
      moduleObject (groundSemifree k) (moduleComplex V) :=
  Subtype.ext (Subtype.ext (CoherentNerve.eq_vertexOf_obj _))

/-- The maps out of the complex of a module, on the connective complexes. -/
abbrev mapsFromModule (V : ModuleCat.{u} k) :
    (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶ SSet.kanComplexNerve.{u} :=
  connectiveToModules k ≫ (moduleNerveIso (groundSemifree k)).inv ≫
    CoherentNerve.mapOfEnriched (CoherentNerve.mapsOutFunctor (moduleSource V))

/-- They are corepresented by that complex. -/
theorem exists_isUniversalArrow_mapsFromModule (V : ModuleCat.{u} k) :
    ∃ θ : Edge SSet.kanComplexNerve.point ((mapsFromModule V).app _
        ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm V))),
      IsUniversalArrow (mapsFromModule V) θ := by
  have := quasicategory_moduleCategory (groundSemifree k)
  have := SSet.quasicategory_kanComplexNerve.{u}
  obtain ⟨e, he⟩ := exists_iso_connectiveComplexes k
  obtain ⟨η, hη⟩ := CoherentNerve.exists_isUniversalArrow_mapsOutFunctor (moduleSource V)
  have hv := (connectiveToModules_moduleComplexes_vertex V).trans
    (toModuleCategory_vertexOf (R := groundSemifree k) (moduleComplex V)).symm
  have h := exists_isUniversalArrow_comp_iso_fullSubcomplex e (moduleNerveIso (groundSemifree k))
    _ hη (v := (moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm V))
    (by rw [he]; exact hv)
  rw [← Category.assoc e.hom, he] at h
  exact h

variable [CharZero k]

/-- Small sifted diagrams of modules over polynomial algebras have colimits which the maps out of
the complex of a finite free module preserve. -/
theorem exists_isColimitCocone_comp_mapsFromModule {U : ModuleCat.{u} k} {ι : Type} [Finite ι]
    (b : Module.Free.ChooseBasisIndex k U ≃ ι) (K : SSet.{u + 1}) [∀ n, Small.{u} (K.obj n)]
    (hs : InfinityCat.IsSifted K) (q : K ⟶ smallNerve.{u} (PolynomialAlgebraCat k)) :
    ∃ (h : K ⊗ Δ[1] ⟶ (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})) (z : _),
      ι₀ ≫ h = q ≫ polynomialIncl k ≫ nerveMap (algebraToModule k) ≫ moduleComplexes k ∧
        IsColimitCocone h z ∧
        IsColimitCocone (h ≫ mapsFromModule U) ((mapsFromModule U).app _ z) := by
  have := quasicategory_connectiveComplexes k
  have := quasicategory_moduleCategory (groundSemifree k)
  obtain ⟨K₀, -, ⟨i⟩⟩ := exists_iso_ulift_of_small.{u, u + 1, u} K
  have hs₀ : InfinityCat.IsSifted K₀ := (isSifted_ulift_iff _).1 (hs.of_iso i.symm)
  let R := groundSemifree k
  let T := moduleNerveIso R
  let p : K₀ ⟶ nerve (PolynomialAlgebraCat k) :=
    { app := fun d => ↾fun x =>
        (show ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) d.unop.len from
          q.app d (i.hom.app d ⟨x⟩)) ⋙ AsSmall.down
      naturality := fun d d' θ => by
        ext x
        exact congrArg (fun y : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k))
          d'.unop.len => y ⋙ AsSmall.down)
          (NatTrans.naturality_apply (i.hom ≫ q) θ ⟨x⟩) }
  let W := polynomialToCommAlg k ⋙ algebraToModule k
  let D := diagramComplex p W
  let V := CoherentNerve.vertexOf (C := (semifreeModules R).Obj) D
  obtain ⟨e, he⟩ := exists_iso_connectiveComplexes k
  let f := q ≫ polynomialIncl k ≫ nerveMap (algebraToModule k) ≫ moduleComplexes k
  have hf : complexDiagram p W ≫ T.hom = i.hom ≫ f ≫ connectiveToModules k := by
    simp only [f, Category.assoc]
    rw [moduleComplexes_connectiveToModules]
    rfl
  let g₁ := (diagramComplexCocone p W).cylinder ≫ T.hom
  have hc₁ : IsColimitCocone g₁ (T.hom.app _ V) :=
    (isColimitCocone_diagramComplexCocone p W).comp_iso T
  have hg₀ : ι₀ ≫ g₁ = (i.hom ≫ f) ≫ connectiveToModules k := by
    rw [← Category.assoc, CoherentNerve.StrictCocone.ι₀_cylinder]
    exact hf.trans (Category.assoc _ _ _).symm
  have hg₁ : ι₁ ≫ g₁ = SSet.const (T.hom.app _ V) := hc₁.choose
  let Q : Set ((moduleCategory R) _⦋0⦌) := {x | ∀ a, ∀ n : ℤ, n < 0 →
    ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes n}
  have hV : T.hom.app _ V ∈ Q := fun a n hn => by
    refine (forall_tupleOf_iff _ n).2 ?_ a
    rw [show T.hom.app _ V = moduleObject R D from toModuleCategory_vertexOf _,
      moduleOf_moduleObject]
    exact homologyVanishes_of_degree_nonneg D (fun j => Int.natCast_nonneg _) hn
  have hQ : ∀ x, (connectiveToModules k).app _ x ∈ Q := fun x => by
    rw [← he]
    exact (vertex_mem_fullSubcomplex_iff _).1 (e.hom.app _ x).2
  have hvert : ∀ w, g₁.app _ w ∈ Q := by
    rintro ⟨x, t⟩
    obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases s
    · exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app (op ⦋0⦌) x) hg₀) (hQ _)
    · exact Set.mem_of_eq_of_mem ((congrArg (fun φ => φ.app (op ⦋0⦌) x) hg₁).trans
        (SSet.const_app_vertex _ _)) hV
  let g₂ : SSet.uliftFunctor.{u + 1, u}.obj K₀ ⊗ Δ[1] ⟶
      (InfinityCat.fullSubcomplex (moduleCategory R) Q : SSet.{u + 1}) :=
    SSet.Subcomplex.lift g₁ (range_le_fullSubcomplex _ hvert)
  let x₂ : (InfinityCat.fullSubcomplex (moduleCategory R) Q : SSet.{u + 1}) _⦋0⦌ :=
    ⟨T.hom.app _ V, (vertex_mem_fullSubcomplex_iff _).2 hV⟩
  have hc₂ := (isColimitCocone_of_comp_fullSubcomplex_ι g₂ x₂ hc₁).comp_iso e.symm
  have hinv : e.inv ≫ connectiveToModules k = (InfinityCat.fullSubcomplex _ Q).ι := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hg₃ : ι₀ ≫ g₂ ≫ e.inv = i.hom ≫ f := by
    rw [← cancel_mono e.hom, ← cancel_mono (InfinityCat.fullSubcomplex _ Q).ι]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg (ι₀ ≫ ·) (SSet.Subcomplex.lift_ι g₁ _)).trans
      ((hg₀.trans (Category.assoc _ _ _)).trans
        (congrArg (fun c => i.hom ≫ f ≫ c) he).symm)
  have hg₄ : ((i.inv ▷ Δ[1]) ≫ g₂ ≫ e.inv) ≫ mapsFromModule U =
      (i.inv ▷ Δ[1]) ≫ (diagramComplexCocone p W).cylinder ≫
        CoherentNerve.mapOfEnriched (CoherentNerve.mapsOutFunctor (moduleSource U)) := by
    simp only [mapsFromModule, Category.assoc]
    rw [reassoc_of% hinv, reassoc_of% (SSet.Subcomplex.lift_ι g₁ _)]
    simp only [g₁, Category.assoc]
    exact congrArg (fun φ => (i.inv ▷ Δ[1]) ≫ (diagramComplexCocone p W).cylinder ≫ φ)
      (T.hom_inv_id_assoc _)
  refine ⟨(i.inv ▷ Δ[1]) ≫ g₂ ≫ e.inv, _, ?_, hc₂.iso_comp i.symm, ?_⟩
  · rw [ι₀_comp_assoc, hg₃, Iso.inv_hom_id_assoc]
  · rw [hg₄]
    have hx : (connectiveToModules k).app _ (e.inv.app _ x₂) = T.hom.app _ V :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hinv (op ⦋0⦌)) x₂
    have ha : (mapsFromModule U).app _ (e.inv.app _ x₂) =
        (CoherentNerve.mapOfEnriched (CoherentNerve.mapsOutFunctor (moduleSource U))).app _ V :=
      congrArg
        ((CoherentNerve.mapOfEnriched (CoherentNerve.mapsOutFunctor (moduleSource U))).app _)
        ((congrArg (T.inv.app _) hx).trans (T.hom_inv_id_app_apply _ V))
    exact ha.symm ▸ (isColimitCocone_mapsOut_diagramComplexCocone p W hs₀ b).iso_comp i.symm

/-- The maps out of the complex of a finite free module carry the colimits of small sifted
diagrams of modules over polynomial algebras to colimits. -/
theorem isColimitCocone_comp_mapsFromModule {U : ModuleCat.{u} k} {ι : Type} [Finite ι]
    (b : Module.Free.ChooseBasisIndex k U ≃ ι) (K : SSet.{u + 1}) (hK : ∀ n, Small.{u} (K.obj n))
    (hs : InfinityCat.IsSifted K) (q : K ⟶ smallNerve.{u} (PolynomialAlgebraCat k))
    (h : K ⊗ Δ[1] ⟶ (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})) (z : _)
    (hq : ι₀ ≫ h = q ≫ polynomialIncl k ≫ nerveMap (algebraToModule k) ≫ moduleComplexes k)
    (hh : IsColimitCocone h z) :
    IsColimitCocone (h ≫ mapsFromModule U) ((mapsFromModule U).app _ z) := by
  have := SSet.quasicategory_kanComplexNerve.{u}
  obtain ⟨h', z', hq', hh', hg'⟩ :=
    exists_isColimitCocone_comp_mapsFromModule b K hs q
  exact isColimitCocone_comp_of_eq _ (hq'.trans hq.symm) hh' hg' hh

/-- A functor corepresented by the module of variables carries those colimits to colimits. -/
theorem exists_isColimitCocone_comp_variablesModule (R : PolynomialAlgebraCat k) :
    ∃ (g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
        SSet.kanComplexNerve.{u})
      (θ : Edge SSet.kanComplexNerve.point (g.app _ ((moduleComplexes k).app (op ⦋0⦌)
        (nerveEquiv.symm (variablesModule R))))),
      IsUniversalArrow g θ ∧ ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)),
        InfinityCat.IsSifted K → ∀ (q : K ⟶ smallNerve.{u} (PolynomialAlgebraCat k))
          (h : K ⊗ Δ[1] ⟶ (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})) z,
          ι₀ ≫ h = q ≫ polynomialIncl k ≫ nerveMap (algebraToModule k) ≫ moduleComplexes k →
            IsColimitCocone h z → IsColimitCocone (h ≫ g) (g.app _ z) := by
  have : Module.Finite k (variablesModule R) :=
    inferInstanceAs (Module.Finite k (Fin R.arity → k))
  obtain ⟨θ, hθ⟩ := exists_isUniversalArrow_mapsFromModule (variablesModule R)
  exact ⟨mapsFromModule (variablesModule R), θ, hθ, fun K hK hs q h z hq hh =>
    isColimitCocone_comp_mapsFromModule
      (Fintype.equivFin (Module.Free.ChooseBasisIndex k (variablesModule R))) K hK hs q h z hq hh⟩

end DerivedGeometry

end
