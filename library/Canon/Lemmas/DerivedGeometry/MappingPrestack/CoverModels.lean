import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverFibreProduct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.DerivedGeometry.Postnikov.MappingFibration

/-!
# Models of a cover by two basic opens

For cycles `a` and `b` of degree zero of a semifree algebra `R` with classes adding up to one,
there is a commutative square of semifree algebras under `R` whose first corner is equivalent to
`R`, whose other corners are coCartesian localisations at `a`, at `b` and at their product, and
whose first corner maps onto the fibre product of the other two with acyclic kernel.

## Main results

* `DerivedGeometry.exists_coverModels`: the square.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
open CommDGAlgCat (zeroCycles zeroBoundaries zeroCyclesMap zeroHomologyMap
  fibreProduct fibreFst fibreSnd fibreLift)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Inverts

variable {P Q S : CommAlgCat.{u} k}

/-- Inverting one element and then another inverts their product. -/
theorem InvertsUniversally.comp {F : P ⟶ Q} {G : Q ⟶ S} {r s : P} (hF : InvertsUniversally F r)
    (hG : InvertsUniversally G (F.hom s)) : InvertsUniversally (F ≫ G) (r * s) := by
  refine ⟨?_, fun T g hg => ?_⟩
  · rw [map_mul]
    exact (hF.1.map G.hom).mul hG.1
  · rw [map_mul] at hg
    obtain ⟨h, hh, hu⟩ := hF.2 T g (isUnit_of_mul_isUnit_left hg)
    obtain ⟨l, hl, hul⟩ := hG.2 T h (by
      have e : h.hom (F.hom s) = g.hom s := by rw [← hh]; rfl
      rw [e]
      exact isUnit_of_mul_isUnit_right hg)
    exact ⟨l, (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) hl).trans hh),
      fun l' hl' => hul l' (hu _ ((Category.assoc _ _ _).symm.trans hl'))⟩

/-- An isomorphism inverts one. -/
theorem invertsUniversally_one_of_isIso (F : P ⟶ Q) [IsIso F] : InvertsUniversally F 1 :=
  ⟨by rw [map_one]; exact isUnit_one, fun _ g _ =>
    ⟨inv F ≫ g, IsIso.hom_inv_id_assoc _ _, fun h hh => by
      rw [← hh, IsIso.inv_hom_id_assoc]⟩⟩

/-- Composing with an isomorphism keeps universal inversion. -/
theorem InvertsUniversally.comp_isIso {F : P ⟶ Q} {r : P} (hF : InvertsUniversally F r)
    (G : Q ⟶ S) [IsIso G] : InvertsUniversally (F ≫ G) r := by
  have h := hF.comp (G := G) (s := 1) (by
    rw [map_one]
    exact invertsUniversally_one_of_isIso G)
  rwa [mul_one] at h

end Inverts

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The map of algebras of an edge with an inverse is an isomorphism. -/
theorem isIso_edgeMap_of_invStruct {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    {s t : B _⦋0⦌} {e : SSet.Edge s t} (I : e.InvStruct) : IsIso (edgeMap π e) :=
  ⟨nerve.homEquiv (I.inv.map (𝟙 B ≫ π)),
    (nerve.homEquiv_comp (I.homInvId.map (𝟙 B ≫ π))).trans (by
      rw [SSet.Edge.map_id]
      exact nerve.homEquiv_id _),
    (nerve.homEquiv_comp (I.invHomId.map (𝟙 B ≫ π))).trans (by
      rw [SSet.Edge.map_id]
      exact nerve.homEquiv_id _)⟩

variable {X Y Z : (semifreeAlgebras k).Obj}

/-- The maps of algebras of the edges of maps compose. -/
theorem edgeMap_dgEdge_comp (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    edgeMap (dgAlgebraPiZero k) (dgEdge (f ≫ g)) =
      edgeMap (dgAlgebraPiZero k) (dgEdge f) ≫ edgeMap (dgAlgebraPiZero k) (dgEdge g) := by
  simp only [edgeMap_dgEdge, homOfMap_comp, Functor.map_comp, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The class of a cycle of degree zero in the algebra of its vertex. -/
def cycleClassAt (X : (semifreeAlgebras k).Obj) (a : zeroCycles X.1) :
    pointRing (dgAlgebraPiZero k) (𝟙 _) (dgVertex X) :=
  (constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm).hom (CommDGAlgCat.toZeroHomology X.1 a)

/-- The classes of cycles are natural. -/
theorem edgeMap_cycleClassAt (f : X.1 ⟶ Y.1) (a : zeroCycles X.1) :
    (edgeMap (dgAlgebraPiZero k) (dgEdge f)).hom (cycleClassAt X a) =
      cycleClassAt Y (zeroCyclesMap f a) := by
  have h : (constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm) ≫
      edgeMap (dgAlgebraPiZero k) (dgEdge f) = CommAlgCat.ofHom (zeroHomologyMap f) ≫
        constantsClass Y ≫ eqToHom (pointRing_dgVertex Y).symm := by
    rw [edgeMap_dgEdge, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      reassoc_of% constantsClass_naturality]
  exact congrArg (fun F => F.hom (CommDGAlgCat.toZeroHomology X.1 a)) h

/-- Every element of the algebra of a vertex is the class of a cycle. -/
theorem exists_cycleClassAt_eq (X : (semifreeAlgebras k).Obj)
    (r : pointRing (dgAlgebraPiZero k) (𝟙 _) (dgVertex X)) : ∃ a, cycleClassAt X a = r := by
  have := isIso_constantsClass X
  obtain ⟨x, hx⟩ := ((ConcreteCategory.isIso_iff_bijective
    (constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm)).1 inferInstance).2 r
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨a, hx⟩

/-- The localisation inverts the class universally. -/
theorem Localisation.invertsUniversally_incl (R : (semifreeAlgebras k).Obj)
    (a : zeroCycles R.1) :
    InvertsUniversally (edgeMap (dgAlgebraPiZero k)
      (dgEdge (X := R) (Y := Localisation.obj R a) (Localisation.incl a))) (cycleClassAt R a) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  exact Localisation.existsUnique_of_isUnit R a (E := Localisation.obj R a) (Localisation.incl a)
    (Localisation.isLocalization_zeroMap a G)

/-- The extension by contractible pairs of cells gives an isomorphism of algebras. -/
theorem TrivialCells.isIso_edgeMap_incl (R : (semifreeAlgebras k).Obj) {ι : Type u}
    (n : ι → ℕ) :
    IsIso (edgeMap (dgAlgebraPiZero k)
      (dgEdge (X := R) (Y := TrivialCells.extensionObj R n) (TrivialCells.incl R.1 n))) := by
  obtain ⟨e, he, ⟨I⟩⟩ := TrivialCells.exists_invStruct R n
  exact isIso_edgeMap_of_invStruct _ (I.ofEq he)

/-- **Models of a cover by two basic opens.** -/
theorem exists_coverModels (R : (semifreeAlgebras k).Obj) (a b : zeroCycles R.1)
    (hab : a + b - 1 ∈ zeroBoundaries R.1) :
    ∃ (A X Y Z : (semifreeAlgebras k).Obj) (i : R.1 ⟶ A.1) (p : A.1 ⟶ X.1) (q : A.1 ⟶ Y.1)
      (u : X.1 ⟶ Z.1) (v : Y.1 ⟶ Z.1) (hpq : p ≫ u = q ≫ v),
      (∀ (m : ℕ), ∀ t ∈ Z.1.obj.deg ((m : ℤ) + 1), ∃ s, u.hom.toAlgHom s = t) ∧
      Function.Surjective (fibreLift p q hpq).hom.toAlgHom ∧
      (∀ x, (fibreLift p q hpq).hom.toAlgHom x = 0 → A.1.obj.d x = 0 →
        ∃ c, (fibreLift p q hpq).hom.toAlgHom c = 0 ∧ A.1.obj.d c = x) ∧
      (DGAlgebra k).IsInvertibleEdge (dgEdge i).edge ∧
      IsIso (edgeMap (dgAlgebraPiZero k) (dgEdge i)) ∧
      IsCoCartesianEdge (dgAlgebraPiZero k) (dgEdge (i ≫ p)).edge ∧
      InvertsUniversally (edgeMap (dgAlgebraPiZero k) (dgEdge (i ≫ p))) (cycleClassAt R a) ∧
      IsCoCartesianEdge (dgAlgebraPiZero k) (dgEdge (i ≫ q)).edge ∧
      InvertsUniversally (edgeMap (dgAlgebraPiZero k) (dgEdge (i ≫ q))) (cycleClassAt R b) ∧
      IsCoCartesianEdge (dgAlgebraPiZero k) (dgEdge ((i ≫ p) ≫ u)).edge ∧
      InvertsUniversally (edgeMap (dgAlgebraPiZero k) (dgEdge ((i ≫ p) ≫ u)))
        (cycleClassAt R a * cycleClassAt R b) := by
  let W := Localisation.obj R a
  let b' : zeroCycles W.1 := zeroCyclesMap (Localisation.incl a) b
  let Z := Localisation.obj W b'
  obtain ⟨ι, n, u, hju, husurj⟩ :=
    exists_positive_surjective_replacement W (S := Z.1) (Localisation.incl b')
  let j := TrivialCells.incl W.1 n
  let Y := Localisation.obj R b
  let v : Y.1 ⟶ Z.1 := Localisation.map (Localisation.incl a) b
  have hcomm : (Localisation.incl a ≫ j) ≫ u = Localisation.incl b ≫ v := by
    rw [Category.assoc, hju, Localisation.incl_map]
  obtain ⟨κ, l, φ, hφ, hφsurj⟩ := exists_positive_surjective_replacement R
    (fibreLift (Localisation.incl a ≫ j) (Localisation.incl b) hcomm)
  have hpq : (φ ≫ fibreFst u v) ≫ u = (φ ≫ fibreSnd u v) ≫ v := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (φ ≫ ·) (ObjectProperty.hom_ext _
      (DGAlgCat.Hom.ext (AlgHom.ext fun x => x.2)))
  have hp : TrivialCells.incl R.1 l ≫ φ ≫ fibreFst u v = Localisation.incl a ≫ j :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fibreFst u v) hφ)).trans
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl)))
  have hq : TrivialCells.incl R.1 l ≫ φ ≫ fibreSnd u v = Localisation.incl b :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fibreSnd u v) hφ)).trans
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl)))
  have hs : ∀ m : ℕ, ∀ t ∈ (fibreProduct u v).obj.deg ((m : ℤ) + 1),
      ∃ r ∈ (TrivialCells.extension R.1 l).obj.deg ((m : ℤ) + 1),
        (fibreLift (φ ≫ fibreFst u v) (φ ≫ fibreSnd u v) hpq).hom.toAlgHom r = t := fun m t ht => by
    obtain ⟨r, hr, rfl⟩ := hφsurj m t ht
    exact ⟨r, hr, CommDGAlgCat.fibre_ext rfl rfl⟩
  have h := (CommDGAlgCat.isHomologySquare_of_cover (j := j) (u := u) (v := v)
    (Localisation.isHomologyLocalization_incl a) (Localisation.isHomologyLocalization_incl b)
    (TrivialCells.bijective_homologyModuleMap_incl W.1 n)
    (fun m => hju.symm ▸ Localisation.isHomologyLocalization_incl b' m) hcomm hab).of_bijective
    hp hq (TrivialCells.bijective_homologyModuleMap_incl R.1 l)
  refine ⟨TrivialCells.extensionObj R l, TrivialCells.extensionObj W n, Y, Z,
    TrivialCells.incl R.1 l, φ ≫ fibreFst u v, φ ≫ fibreSnd u v, u, v, hpq,
    fun m t ht => ?_, h.surjective_fibreLift husurj hs (TrivialCells.extensionObj W n).2.deg_eq_bot
      Y.2.deg_eq_bot,
    fun x => h.exists_fibreLift_primitive husurj hs
      (TrivialCells.extensionObj R l).2.deg_eq_bot,
    TrivialCells.isInvertibleEdge_dgEdge R l, TrivialCells.isIso_edgeMap_incl R l, ?_⟩
  · obtain ⟨s, -, hs⟩ := husurj m t ht
    exact ⟨s, hs⟩
  rw [hp, hq, Category.assoc (Localisation.incl a) j u, hju]
  have hW := Localisation.invertsUniversally_incl R a
  have := TrivialCells.isIso_edgeMap_incl W n
  refine ⟨?_, ?_, Localisation.isCoCartesianEdge_incl R b,
    Localisation.invertsUniversally_incl R b, ?_, ?_⟩
  · exact isCoCartesianEdge_dgEdge_comp (X := R) (Y := W) (Z := TrivialCells.extensionObj W n)
      (Localisation.incl a) j (Localisation.isCoCartesianEdge_incl R a)
      (TrivialCells.isCoCartesianEdge_dgEdge W n)
  · rw [edgeMap_dgEdge_comp (X := R) (Y := W) (Z := TrivialCells.extensionObj W n)]
    exact hW.comp_isIso _
  · exact isCoCartesianEdge_dgEdge_comp (X := R) (Y := W) (Z := Z)
      (Localisation.incl a) (Localisation.incl b') (Localisation.isCoCartesianEdge_incl R a)
      (Localisation.isCoCartesianEdge_incl W b')
  · rw [edgeMap_dgEdge_comp (X := R) (Y := W) (Z := Z)]
    refine hW.comp ?_
    rw [edgeMap_cycleClassAt (X := R) (Y := W)]
    exact Localisation.invertsUniversally_incl W b'

end DerivedGeometry

end
