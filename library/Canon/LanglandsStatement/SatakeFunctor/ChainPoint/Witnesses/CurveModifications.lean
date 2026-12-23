import Canon.LanglandsStatement.DiscToCurve
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint.Witnesses.Convolution
import Canon.Lemmas.LanglandsStatement.Hecke.ExtendModifications
import Canon.Lemmas.LanglandsStatement.Hecke.NodeDisc
import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue

/-!
# Chains of modifications on a curve and on the disc

Over a smooth projective curve a chain of modifications off the graphs of some points is the same as
a bundle on the curve with a chain of modifications of its restriction to the disc.  So a chain on
the disc with a trivial first bundle is a point of the convolution Grassmannian of the curve.

## Main definitions and results

* `LanglandsStatement.ChainPoint.Grassmannian`: the convolution Grassmannian, on the curve.
* `LanglandsStatement.ChainPoint.exists_isEquivalence_restrictFrom`
* `LanglandsStatement.ChainPoint.nonempty_trivialised_equivalence`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands InfinityCat
open LanglandsStatement.FactorisationOperation
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)

namespace LanglandsStatement.ChainPoint

variable {ρ : FactorisationOperation.{w}} {k : Type u}

section

variable [CommRing k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  (x : Label ρ → (testScheme R ⟶ X)) (S : Set (Label ρ))

/-- The curve over the test scheme less the graphs of the points with labels in `S`. -/
abbrev curveOff : Over (Spec (CommRingCat.of k)) :=
  graphsComplement fun p : {p // p ∈ ChainNode.pointsAt x S} => p.1

/-- Its inclusion. -/
abbrev curveOffι : curveOff x S ⟶ X ⊗ testScheme R :=
  graphsComplementι _

end

section Curve

variable [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {S : Set (Label ρ)}
  {i : Spec (discRing (offData x S).tuple) ⟶ Limits.pullback X.hom (testScheme R).hom}
  (hi : IsDiscInclusion (offData x S).tuple i)

/-- The disc less the graphs of some points is the open part of the disc. -/
theorem offι_toDisc :
    offι x S ≫ PuncturedDiscData.toDisc (D := offData x ∅) hi =
      PuncturedDiscData.toDisc (D := offData x S) hi := by
  let f : offData x ∅ ⟶ offData x S :=
    { map := 𝟙 R
      exists_eq := fun q h => ⟨q, h,
        (congrArg (· ≫ q) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp q)⟩
      mem_punctured := fun _ h => ((ChainNode.mem_pointsAt x).1 h).elim fun _ h => h.1.elim }
  have hid : Spec.map (PuncturedDiscData.isSubtuple f).discMap = 𝟙 _ := by
    rw [(PuncturedDiscData.isSubtuple f).discMap_id (PuncturedDiscData.testHom_id R), Spec.map_id]
  refine Over.OverMorphism.ext ?_
  change Spec.map (PuncturedDiscData.functionsMap f) ≫ _ = _
  refine (IsAffineOpen.SpecMap_appLE_fromSpec (Spec.map (PuncturedDiscData.isSubtuple f).discMap)
    (hi.isAffineOpen_puncturedAt (offData x ∅).puncturedLabels)
    (hi.isAffineOpen_puncturedAt (offData x S).puncturedLabels)
    (PuncturedDiscData.puncturedAt_le f)).trans ?_
  rw [hid]
  exact Category.comp_id _

/-- The disc without punctures is the whole disc. -/
theorem isIso_toDisc_empty {hi : IsDiscInclusion (offData x ∅).tuple i} :
    IsIso (PuncturedDiscData.toDisc (D := offData x ∅) hi).left := by
  refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ ?_
  rw [PuncturedDiscData.opensRange_toDisc, eq_top_iff]
  intro q _ hq
  obtain ⟨p, ⟨⟨p', hp'⟩, -⟩, -⟩ := Set.mem_iUnion₂.1 hq
  obtain ⟨_, h, -⟩ := (ChainNode.mem_pointsAt x).1 hp'
  exact h

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]

set_option backward.isDefEq.respectTransparency false in
/-- **Modifications on the disc off some graphs extend to the curve.** -/
theorem extendsModifications_disc {h : discOff x S ⟶ curveOff x S}
    (e : h ≫ curveOffι x S =
      offι x S ≫ PuncturedDiscData.toDisc (D := offData x ∅) hi ≫ discTupleOverι i) :
    SchemeTorsor.ExtendsModifications e ((Spec (.of H)).asOver (Spec (.of k))) := by
  classical
  let t := (offData x S).tuple
  let φ : {p // p ∈ ChainNode.pointsAt x S} → {p // p ∈ ChainNode.pointsAt x Set.univ} :=
    fun p => ⟨p.1, (offData x S).punctured_subset p.2⟩
  let pD := PuncturedDiscData.toDisc (D := offData x S) hi
  have hpD : pD.left.opensRange = puncturedAt t (Set.range φ) := by
    refine (PuncturedDiscData.opensRange_toDisc (D := offData x S) hi).trans
      (congrArg (puncturedAt t) ?_)
    rw [Subtype.range_val]
    exact Set.ext fun p => ⟨fun hp => ⟨⟨p.1, hp⟩, rfl⟩, fun ⟨q, hq⟩ => hq ▸ q.2⟩
  have hq : pD ≫ discTupleOverι i = h ≫ graphsComplementι (t ∘ φ) := by
    rw [show pD = _ from (offι_toDisc hi).symm, Category.assoc]
    exact e.symm
  have hp := hi.hasGlueCharts_partial φ pD h hpD hq
  let τ := PuncturedDiscData.toDisc (D := offData x ∅) hi
  have : IsIso ((Over.forget _).map τ) := isIso_toDisc_empty (S := S) (hi := hi)
  have : IsIso τ := isIso_of_reflects_iso τ (Over.forget _)
  have hs : IsPullback h (offι x S) (curveOffι x S) (τ ≫ discTupleOverι i) :=
    (hi.isPullback_puncturedAt φ pD h hpD hq).flip.of_iso (Iso.refl _) (Iso.refl _) (asIso τ).symm
      (Iso.refl _) (by simp) (by simp [pD, ← offι_toDisc hi, τ])
      ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp)
  let j := graphsComplementRelabel φ t
  have hj : j ≫ curveOffι x S = graphsComplementι t := graphsComplementRelabel_ι φ t
  have : IsOpenImmersion (𝟙 (X ⊗ testScheme R) : _ ⟶ _).left := by
    rw [Over.id_left]
    infer_instance
  have hc : HasGlueCharts (j ≫ curveOffι x S) (τ ≫ discTupleOverι i) := by
    rw [hj]
    exact (hi.hasGlueCharts (exists_regular_equation t)).of_isPullback (c₀ := 𝟙 _) (pU := 𝟙 _)
      (pD := τ) (IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)
      (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩)
  have : CompactSpace (X ⊗ testScheme R).left := by
    have : CompactSpace (testScheme R).left := inferInstanceAs (CompactSpace (Spec _))
    exact QuasiCompact.compactSpace_of_compactSpace
      (Limits.pullback.snd X.hom (testScheme R).hom)
  exact hc.extendsModifications hp hs hc.canGlue

/-- The disc less the graphs of some points maps to the curve less these graphs. -/
theorem exists_toCurveOff : ∃ h : discOff x S ⟶ curveOff x S, h ≫ curveOffι x S =
    offι x S ≫ PuncturedDiscData.toDisc (D := offData x ∅) hi ≫ discTupleOverι i := by
  classical
  let f := offι x S ≫ PuncturedDiscData.toDisc (D := offData x ∅) hi ≫ discTupleOverι i
  have hf : Set.range f.left ⊆ Set.range (curveOffι x S).left := by
    rintro _ ⟨p, rfl⟩
    refine (Set.ext_iff.1 (Scheme.Opens.range_ι _) _).2 ?_
    have hf : f = PuncturedDiscData.toDisc (D := offData x S) hi ≫ discTupleOverι i := by
      rw [← offι_toDisc hi, Category.assoc]
    rw [hf]
    let z := (PuncturedDiscData.toDisc (D := offData x S) hi).left p
    change i z ∈ graphsComplementOpens fun p : {p // p ∈ ChainNode.pointsAt x S} => p.1
    have hz : z ∈ (PuncturedDiscData.toDisc (D := offData x S) hi).left.opensRange := ⟨p, rfl⟩
    rw [PuncturedDiscData.opensRange_toDisc, ← hi.preimage_graphsComplementOpens] at hz
    change i z ∈ graphsComplementOpens _ at hz
    rw [mem_graphsComplementOpens] at hz ⊢
    exact fun q => hz ⟨⟨q.1, (offData x S).punctured_subset q.2⟩, q.2⟩
  exact ⟨Over.homMk (IsOpenImmersion.lift (curveOffι x S).left f.left hf)
    ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w f)),
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

/-- The map of the disc to the curve is given by the inclusion of the disc. -/
theorem isDiscToCurve_toDisc {hi : IsDiscInclusion (offData x ∅).tuple i} :
    IsDiscToCurve (offData x ∅) (𝟙 R)
      (PuncturedDiscData.toDisc (D := offData x ∅) hi ≫ discTupleOverι i) := by
  refine ⟨i, hi, ?_⟩
  have ht : testMap (X := X) (testHom (𝟙 R)) = 𝟙 _ := by
    rw [PuncturedDiscData.testHom_id]
    have e {Z : Scheme.{u}} (f : (X ⊗ testScheme R).left ⟶ Z) : f ≫ 𝟙 Z = 𝟙 _ ≫ f :=
      (Category.comp_id f).trans (Category.id_comp f).symm
    exact Limits.pullback.hom_ext ((Limits.pullback.lift_fst _ _ _).trans (e _))
      ((Limits.pullback.lift_snd _ _ _).trans (e _))
  have hto : (puncturedAt (offData x ∅).tuple (offData x ∅).puncturedLabels).toSpecΓ ≫
      (PuncturedDiscData.toDisc (D := offData x ∅) hi).left =
        (puncturedAt (offData x ∅).tuple (offData x ∅).puncturedLabels).ι :=
    (hi.isAffineOpen_puncturedAt (offData x ∅).puncturedLabels).toSpecΓ_fromSpec
  rw [ht, Over.comp_left]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) hto).trans
    (congrArg (_ ≫ ·) (Category.comp_id i)).symm)

/-- Chains of modifications of a bundle on a curve are those of its restriction to the disc. -/
theorem isEquivalence_restrictFrom_toDisc {m : ℕ} {S : Fin m → Set (Label ρ)}
    {i : Spec (discRing (offData x ∅).tuple) ⟶ Limits.pullback X.hom (testScheme R).hom}
    (hi : IsDiscInclusion (offData x ∅).tuple i)
    (h : ∀ i, discOff x (S i) ⟶ curveOff x (S i))
    (e : ∀ j, h j ≫ curveOffι x (S j) = offι x (S j) ≫
      PuncturedDiscData.toDisc (D := offData x ∅) hi ≫ discTupleOverι i)
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)) :
    (Modifications.restrictFrom _ h e P).IsEquivalence :=
  Modifications.isEquivalence_restrictFrom
    (fun j => extendsModifications_disc (S := S j) hi (e j)) P

/-- **Chains of modifications of a bundle on a curve are those of its restriction to the disc.** -/
theorem exists_isEquivalence_restrictFrom {m : ℕ} (x : Label ρ → (testScheme R ⟶ X))
    (S : Fin m → Set (Label ρ)) :
    ∃ (g : discOff x ∅ ⟶ X ⊗ testScheme R) (h : ∀ i, discOff x (S i) ⟶ curveOff x (S i))
      (e : ∀ i, h i ≫ curveOffι x (S i) = offι x (S i) ≫ g),
      IsDiscToCurve (offData x ∅) (𝟙 R) g ∧
        ∀ P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R),
          (Modifications.restrictFrom g h e P).IsEquivalence := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (offData x ∅).tuple
  have hh := fun j => exists_toCurveOff (S := S j) hi
  refine ⟨PuncturedDiscData.toDisc (D := offData x ∅) hi ≫ discTupleOverι i,
    fun j => (hh j).choose, fun j => (hh j).choose_spec, isDiscToCurve_toDisc (S := ∅) (hi := hi),
    fun P => isEquivalence_restrictFrom_toDisc hi _ _ P⟩

/-- An affine group over a field is flat. -/
instance (H : Type u) [CommRing H] [HopfAlgebra k H] :
    Flat ((Spec (.of H)).asOver (Spec (.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2 Module.Flat.of_free)

/-- An affine group is of finite presentation when its functions are. -/
instance : LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2 inferInstance)

end Curve

section Trivialised

variable [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {m : ℕ}

/-- **The convolution Grassmannian**: torsors `E_0`, …, `E_m` on the curve over the test scheme,
isomorphisms of `E_(i-1)` and `E_i` off the graphs of the points with labels in `S i`, and a
trivialisation of `E_0`. -/
abbrev Grassmannian {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
    (x : Label ρ → (testScheme R ⟶ X)) (S : Fin m → Set (Label ρ))
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] : Type _ :=
  CostructuredArrow (Modifications.start (fun i => curveOffι x (S i)) G)
    (SchemeTorsor.trivial G (X ⊗ testScheme R))

variable {Y D : Over (Spec (CommRingCat.of k))} {U V : Fin m → Over (Spec (CommRingCat.of k))}
  {o : ∀ i, U i ⟶ Y} {w : ∀ i, V i ⟶ D} {g : D ⟶ Y} {h : ∀ i, V i ⟶ U i}
  {e : ∀ i, h i ≫ o i = w i ≫ g}

open Modifications in
/-- When chains of modifications of the trivial bundle are those of its inverse image, those with a
trivialised first bundle are the same on both sides. -/
theorem nonempty_trivialised_equivalence {C : Type*} [Category C] (F : C ⥤ Modifications w G)
    [F.IsEquivalence] [(restrictFrom g h e (SchemeTorsor.trivial G Y)).IsEquivalence] :
    Nonempty (CostructuredArrow (start o G) (SchemeTorsor.trivial G Y) ≌
      CostructuredArrow (F ⋙ start w G) (SchemeTorsor.trivial G D)) := by
  have := CostructuredArrow.isEquivalence_pre F (start w G) (SchemeTorsor.trivial G D)
  exact ⟨(restrictFrom g h e (SchemeTorsor.trivial G Y)).asEquivalence.trans
    ((CostructuredArrow.mapIso (Sanity.trivialMap (G := G) g).toPullback.symm).trans
      (CostructuredArrow.pre F (start w G) (SchemeTorsor.trivial G D)).asEquivalence.symm)⟩

end Trivialised

end LanglandsStatement.ChainPoint

end
