import Canon.Lemmas.ComplementaryLemmas.StableLifts.NerveFamilies
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement

/-!
# Fibrant complexes in the derived infinity-category

The map from the nerve of the fibrant complexes to the derived infinity-category gives a full and
essentially surjective functor of homotopy categories, the localisation at the quasi-isomorphisms.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

universe w t

noncomputable section

namespace ComplementaryLemmas.StableLift

variable (A : Type (t + 1)) [Category.{t} A] [Abelian A]

/-- The edge of a map of fibrant complexes. -/
theorem map_derivedOfFibrant_edge {x y : (nerve (IsFibrantComplex A).FullSubcategory) _⦋0⦌}
    (e : Edge x y) : (e.map (derivedOfFibrant A)).edge.1 = DGNerve.chainEdge
      ((ChainComplex.cochainComplexEquivalence A).functor.map (nerve.homEquiv e).hom) := by
  have h := congrArg Edge.edge (nerve.homEquiv.symm_apply_apply e)
  refine (congrArg (fun s => ((derivedOfFibrant A).app (op ⦋1⦌) s).1) h).symm.trans ?_
  exact congrArg ((nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

section Product

variable (M : SSet.{t + 1})

/-- Every edge of the derived infinity-category is a map of fibrant complexes. -/
theorem full_hoFunctor_derivedOfFibrant [Quasicategory M] :
    (hoFunctor.map (derivedOfFibrant A ▷ M)).toFunctor.Full := by
  refine ⟨fun {a b} g => ?_⟩
  let D := derivedInfinityCategory A
  have := quasicategory_tensorObj D M
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := D ⊗ M)
    (x := (derivedOfFibrant A ▷ M).app _ x) (y := (derivedOfFibrant A ▷ M).app _ y) g
  let E := ChainComplex.cochainComplexEquivalence A
  obtain ⟨φ, hφ⟩ := DerivedHo.exists_eq_chainEdge (e.map (fst D M))
  let f : nerveEquiv x.1 ⟶ nerveEquiv y.1 := ObjectProperty.homMk (E.functor.preimage φ)
  let ε₁ : Edge x.1 y.1 := nerve.homEquiv.symm f
  have hε : (ε₁.map (derivedOfFibrant A)).edge = (e.map (fst D M)).edge := Subtype.ext (by
    rw [map_derivedOfFibrant_edge, Equiv.apply_symm_apply, hφ]
    exact congrArg DGNerve.chainEdge (E.functor.map_preimage φ))
  let ε : Edge (X := nerve _ ⊗ M) x y := Edge.mk (ε₁.edge, (e.map (snd D M)).edge)
    (Prod.ext ε₁.src_eq (e.map (snd D M)).src_eq) (Prod.ext ε₁.tgt_eq (e.map (snd D M)).tgt_eq)
  exact ⟨Truncated.HomotopyCategory.homMk ε.toTruncated,
    congrArg (fun z => Truncated.HomotopyCategory.homMk (Edge.toTruncated z))
      (Edge.ext (Prod.ext hε rfl) : ε.map (derivedOfFibrant A ▷ M) = e)⟩

/-- Every object of the derived infinity-category is a fibrant complex. -/
theorem essSurj_hoFunctor_derivedOfFibrant :
    (hoFunctor.map (derivedOfFibrant A ▷ M)).toFunctor.EssSurj := by
  refine ⟨fun d => ?_⟩
  obtain ⟨⟨y, m⟩, rfl⟩ := Truncated.HomotopyCategory.mk_surjective d
  let x : (nerve (IsFibrantComplex A).FullSubcategory) _⦋0⦌ :=
    nerveEquiv.symm ⟨derivedUnderlying A y, DerivedHo.isFibrantComplex_derivedUnderlying y⟩
  have h : (derivedOfFibrant A).app _ x = y := DerivedHo.vertex_ext rfl
  exact ⟨hoObj (X := nerve _ ⊗ M) (x, m),
    ⟨eqToIso (congrArg (fun z => hoObj (X := derivedInfinityCategory A ⊗ M) (z, m)) h)⟩⟩

end Product

variable [HasDerivedCategory.{w} A]

/-- A fibrant complex, in the derived category. -/
def fibrantToDerived : (IsFibrantComplex A).FullSubcategory ⥤ DerivedCategory A :=
  (IsFibrantComplex A).ι ⋙ (ChainComplex.cochainComplexEquivalence A).functor ⋙ DerivedCategory.Q

/-- The map from fibrant complexes to the derived infinity-category, on homotopy categories. -/
def hoDerivedOfFibrantIso : (hoFunctor.map (derivedOfFibrant A)).toFunctor ⋙
    DerivedHo.toDerived A ≅ hoNerve _ ⋙ fibrantToDerived A :=
  Truncated.HomotopyCategory.mkNatIso (V := (truncation 2).obj (nerve _))
    (fun x => DerivedHo.toDerivedObjIso ((derivedOfFibrant A).app (op ⦋0⦌) x)) fun x y e => by
      let p := derivedOfFibrant A
      let f := nerve.homEquiv (Edge.ofTruncated e)
      let φ : DerivedHo.complexOf (p.app _ x) ⟶ DerivedHo.complexOf (p.app _ y) :=
        (ChainComplex.cochainComplexEquivalence A).functor.map f.hom
      have h := DerivedHo.toHomotopy_map (φ := φ) ((Edge.ofTruncated e).map p)
        (map_derivedOfFibrant_edge A (Edge.ofTruncated e))
      have h' : (fibrantToDerived A).map ((hoNerve _).map (Truncated.HomotopyCategory.homMk e)) =
          DerivedCategory.Q.map φ :=
        congrArg (fibrantToDerived A).map (hoNerve_map (Edge.ofTruncated e))
      refine Eq.trans (congrArg (· ≫ _) (congrArg DerivedCategory.Qh.map h)) ?_
      refine Eq.trans ?_ (congrArg (_ ≫ ·) h').symm
      exact (DerivedCategory.quotientCompQhIso A).hom.naturality φ

/-- A functorial fibrant replacement, compatible with the maps to the derived category. -/
theorem exists_fibrant_iso [IsGrothendieckAbelian.{t} A] :
    ∃ R : CochainComplex A ℤ ⥤ (IsFibrantComplex A).FullSubcategory,
      Nonempty (R ⋙ fibrantToDerived A ≅ DerivedCategory.Q) := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{t} A
  let E := ChainComplex.cochainComplexEquivalence A
  let θ : (E.inverse ⋙ 𝟭 _) ⋙ E.functor ⋙ DerivedCategory.Q ⟶
      (E.inverse ⋙ R ⋙ (IsFibrantComplex A).ι) ⋙ E.functor ⋙ DerivedCategory.Q :=
    Functor.whiskerRight (Functor.whiskerLeft E.inverse η) _
  have (X : CochainComplex A ℤ) : IsIso (θ.app X) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      ((quasiIso_cochainComplexEquivalence_functor_map_iff _).2 (hη (E.inverse.obj X)).2)
  have := NatIso.isIso_of_isIso_app θ
  exact ⟨E.inverse ⋙ R, ⟨(asIso θ).symm ≪≫ Functor.isoWhiskerRight E.counitIso DerivedCategory.Q⟩⟩

end ComplementaryLemmas.StableLift
