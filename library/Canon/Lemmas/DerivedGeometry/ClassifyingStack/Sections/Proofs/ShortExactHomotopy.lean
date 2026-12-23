import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ShortExact
import Canon.Lemmas.InfinityCat.Stable.HomotopyTriangles

/-!
# Exactness of the functor from the derived category of comodules to the sections

A functor from the derived category of comodules to the homotopy category of the sections over the
trivial torsors that restricts on complexes to the sections of complexes is additive, sends
triangles to sequences exact in the middle and takes the inverse shift to desuspension.

## Main results

* `DerivedGeometry.ComoduleTuple.bicartesianOnShortExact_of_iso`;
* `DerivedGeometry.ComoduleTuple.exactness_of_iso`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite Simplicial SSet
  InfinityCat InfinityFoundations MonoidalCategory
open scoped ZeroObject

noncomputable section

namespace InfinityCat

open Truncated.HomotopyCategory (homMk)

/-- Edges with the same underlying simplex give the same arrow of the homotopy category. -/
theorem arrow_mk_homMk_eq_of_edge_eq {C : SSet.{u}} {x y x' y' : C _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x' y'} (h : e.edge = e'.edge) :
    Arrow.mk (homMk e.toTruncated) = Arrow.mk (homMk e'.toTruncated) := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

/-- A commuting square, moved along identifications of the objects. -/
theorem conj_comp_eq {D : Type*} [Category D] {a b a' b' c d : D} {x : a ⟶ b} {m : a' ⟶ b'}
    (e : a = a') (e' : b = b') (h : x = eqToHom e ≫ m ≫ eqToHom e'.symm) (T₁ : a' ≅ c)
    (T₂ : b' ≅ d) {n : c ⟶ d} (hn : m ≫ T₂.hom = T₁.hom ≫ n) :
    x ≫ (eqToIso e' ≪≫ T₂).hom = (eqToIso e ≪≫ T₁).hom ≫ n := by
  subst e e'
  simp [h, hn]

end InfinityCat

namespace DerivedGeometry.ComoduleTuple

open TrivialTorsors
open Truncated.HomotopyCategory (homMk)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
  [HasDerivedCategory.{w} (Comod.{u, u, u} k H)]
  {Φ : DerivedCategory (Comod.{u, u, u} k H) ⥤
    hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})}
  (i : toCochainFunctor k H ⋙ DerivedCategory.Q ⋙ Φ ≅ toSectionsHo k H)

include hpres i in
/-- Such a functor keeps zero objects. -/
theorem isZero_map_of_iso {z : DerivedCategory (Comod.{u, u, u} k H)} (hz : IsZero z) :
    IsZero (Φ.obj z) := by
  let X := (toCochainFunctor k H).objPreimage 0
  have h₀ : IsZero ((toCochainFunctor k H).obj X) :=
    (isZero_zero _).of_iso ((toCochainFunctor k H).objObjPreimageIso 0)
  exact ((isZero_toSectionsHo hpres h₀).of_iso (i.app X)).of_iso
    (Φ.mapIso (hz.iso (DerivedCategory.Q.map_isZero h₀)))

include hpres i in
/-- Such a functor sends short exact sequences of complexes to bicartesian squares. -/
theorem bicartesianOnShortExact_of_iso : BicartesianOnShortExact Φ := by
  intro S hS
  let F := toCochainFunctor k H
  let ε := fun K => F.objObjPreimageIso K
  let W := F.objPreimage 0
  have hW : IsZero (F.obj W) := (isZero_zero _).of_iso (ε 0)
  let f := F.preimage ((ε S.X₁).hom ≫ S.f ≫ (ε S.X₂).inv)
  let g := F.preimage ((ε S.X₂).hom ≫ S.g ≫ (ε S.X₃).inv)
  let v : F.objPreimage S.X₁ ⟶ W := F.preimage 0
  let q : W ⟶ F.objPreimage S.X₃ := F.preimage 0
  have hsq : f ≫ g = v ≫ q := F.map_injective (by simp [f, g, v, q])
  have h₀ : F.map f ≫ F.map g = 0 := by simp [f, g]
  have hS' : (ShortComplex.mk _ _ h₀).ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (ε S.X₁).symm (ε S.X₂).symm (ε S.X₃).symm (by simp [f]) (by simp [g])) hS
  obtain ⟨hpo, hpb⟩ :=
    isPushoutSquare_and_isPullbackSquare_toSections hpres hsq hW h₀ hS'
  obtain ⟨h₁, h₂, h₃, -⟩ := sectionsSquare_edges hsq
  let t := fun K => (i.app (F.objPreimage K)).symm ≪≫ Φ.mapIso (DerivedCategory.Q.mapIso (ε K))
  have nat : ∀ {K K' : CochainComplex (Comod.{u, u, u} k H) ℤ} (u : K ⟶ K'),
      (toSectionsHo k H).map (F.preimage ((ε K).hom ≫ u ≫ (ε K').inv)) ≫ (t K').hom =
        (t K).hom ≫ Φ.map (DerivedCategory.Q.map u) := fun {K K'} u => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (i.inv.naturality (F.preimage ((ε K).hom ≫ u ≫ (ε K').inv)))).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (i.inv.app (F.objPreimage K) ≫ ·) ?_
    change Φ.map (DerivedCategory.Q.map (F.map _)) ≫ Φ.map (DerivedCategory.Q.map (ε K').hom) =
      Φ.map (DerivedCategory.Q.map (ε K).hom) ≫ Φ.map (DerivedCategory.Q.map u)
    simp [F.map_preimage, ← Functor.map_comp]
  obtain ⟨hu, hx, hf⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_mk_homMk_eq_of_edge_eq
    (e := (unitSquareEdge 0 0 1 0).map (sectionsSquare hsq))
    (e' := (nerve.edgeMk f).map (toSectionsUnderlying k H)) h₁)
  obtain ⟨hy, hz, hg⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_mk_homMk_eq_of_edge_eq
    (e := (unitSquareEdge 1 0 1 1).map (sectionsSquare hsq))
    (e' := (nerve.edgeMk g).map (toSectionsUnderlying k H)) h₃)
  have hv := congrArg ((underlying (sectionsProj k H) : SSet.{u + 1}).δ 0) h₂
  have hzero : IsZeroVertex (underlying (sectionsProj k H) : SSet.{u + 1})
      ((sectionsSquare hsq).app _ (unitSquareVertex 0 1)) := by
    obtain ⟨M, hM⟩ := exists_eq_point W
    have e := ((unitSquareEdge 0 0 0 1).map (sectionsSquare hsq)).tgt_eq.symm.trans
      (hv.trans ((nerve.edgeMk v).map (toSectionsUnderlying k H)).tgt_eq)
    rw [e, hM]
    exact isZeroVertex_toSectionsUnderlying hpres (eq_zero_of_isZero (hM ▸ hW))
  refine ⟨sectionsSquare hsq, hpb, hpo, hzero, ?_⟩
  exact ⟨eqToIso hu ≪≫ t S.X₁, eqToIso hx ≪≫ t S.X₂, eqToIso hz ≪≫ t S.X₃,
    conj_comp_eq hu hx hf _ _ (nat S.f), conj_comp_eq hy hz hg _ _ (nat S.g)⟩

variable [Preadditive (hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}))]
  [HasShift (hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})) ℤ]

include hpres i in
/-- **Additivity, exactness in the middle and compatibility with suspension.** -/
theorem exactness_of_iso
    (φ : SuspensionIso (underlying (sectionsProj k H) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})) (1 : ℤ))) :
    Φ.Additive ∧
    (∀ T : Triangle (DerivedCategory (Comod.{u, u, u} k H)), T ∈ distTriang _ →
      ∀ (X : hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}))
        (f : X ⟶ Φ.obj T.obj₂), f ≫ Φ.map T.mor₂ = 0 → ∃ g, g ≫ Φ.map T.mor₁ = f) ∧
    ∀ Y : DerivedCategory (Comod.{u, u, u} k H),
      Nonempty ((Φ.obj (Y⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ≅ Φ.obj Y) := by
  have hC := isStableCategory_sections k H hpres
  have := hC.quasicategory
  have h := bicartesianOnShortExact_of_iso hpres i
  have hz := fun z hz => isZero_map_of_iso hpres i (z := z) hz
  exact ⟨h.additive hC hz, fun T hT X f w => h.exists_comp_map_mor₁_eq hT f w,
    fun Y => h.nonempty_shift_iso hC hz φ Y⟩

end DerivedGeometry.ComoduleTuple
