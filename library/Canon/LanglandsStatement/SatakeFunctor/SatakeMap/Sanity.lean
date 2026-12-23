import Canon.ClassicalLanglands.Pinning.Sanity
import Canon.DerivedGeometry.ClassifyingStack.Sanity
import Canon.InfinityCat.LocallyCoCartesianEdge.Sanity
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily.Sanity
import Canon.LanglandsStatement.SatakeFunctor.BaseColours.Sanity
import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject.Sanity
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap.Sanity.Witnesses
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap.Sanity.Witnesses.Retracts
import Canon.Lemmas.ClassicalLanglands.TorusFreePinning
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.Comodule.TrivialInvariant
import Canon.Lemmas.InfinityCat.HornCollapse
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.InfinityCat.TopPointMap
import Canon.Lemmas.LanglandsTheory.Grassmannian.ZeroPerverse
import Canon.Lemmas.LanglandsTheory.ParallelEdgesFamily
import Canon.Lemmas.LanglandsTheory.RepresentationTests.ConstantFrame
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.FreeValues
import Canon.Lemmas.LanglandsStatement.ParallelMaps
import Canon.Lemmas.LanglandsStatement.PositionPoints
import Canon.Lemmas.LanglandsStatement.SingleColourSheaves
import Canon.Lemmas.LanglandsStatement.TupleSheafFixtures
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup
import Canon.Lemmas.LanglandsStatement.ZeroSatakeFixtures
import Canon.RingTheory.HopfAlgebra.Radical.Sanity

/-!
# Tests for Satake functors

* The identity keeps locally coCartesian edges, a map of the interval onto the first edge of a
  horn over the interval does not, and one of two parallel edges over the interval keeps
  colimits and no values.  Over a point the larger of two elements keeps those edges
  but not the initial object.  Every map to a monomorphism keeps those edges, as they are tested
  over one operation at a time.  Between monoidal infinity-categories the maps that keep them are
  the monoidal functors.
* The trivial line is irreducible of highest weight zero, and the structure sheaf is given by it.
  Sending it to zero gives neither the delta crystal at the unit nor a simple crystal of weight
  zero, so the zero map, which is a map over the operators, is no Satake functor; nor is it the
  identity over the tuples of base colours.
* Zero is perverse on the Grassmannian of any number of points.  For the trivial group the sheaf
  `O[l]` over the colour of `n + 1` points is a perverse value exactly for `l = 0`, whatever `n` is,
  and some half-twisted sheaves satisfy the three conditions on values together.  The last
  two fix no value where no irreducible representation, or no trivial line, is given.
* A Satake functor keeps the colours of its arguments, takes the trivial line to a sheaf with a
  line among its values that is the suspension of a perverse crystal, and has at each point the
  values of a crystal on a power of the curve at the tuple of the point.  It takes sections that
  consist of the values of operations to such sections.
* Being fully faithful on representations holds for the identity and fails where the values have
  a further automorphism, and where parallel maps have one value.  It asks nothing of the maps
  between representations and other sheaves.  So a Satake functor takes two representations to
  isomorphic values only if they are isomorphic, the value of the trivial line at a point has
  another endomorphism than the identity, and the idempotents of the value of a representation are
  values of idempotents.
* For a torus the crystal of the character `μ` of the dual torus is not zero and vanishes at the
  rational points of all positions but `μ`, those of `-μ` among them.
* `GL₂` is its own dual group, but not when the coordinates of the second torus are exchanged.
  Neither the group of two elements nor the additive group is dual to the trivial group, and two
  separate points are no classifying stack.  If there is a Satake functor, the simple coroots are
  the simple roots of the second group, and its prestack is unique up to equivalence.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
open scoped TensorProduct

namespace LanglandsStatement.SatakeMapSanity

open GrassmannianValueFixtures TupleSheafFixtures ZeroSatakeFixtures RepresentationObjectSanity
  LanglandsTheory.ParallelEdges

/-! ## Edges -/

/-- The identity keeps locally coCartesian edges. -/
theorem preservesLocallyCoCartesianEdges_id {A S : SSet.{u}} (p : A ⟶ S) :
    PreservesLocallyCoCartesianEdges p p (𝟙 A) :=
  fun _ h => h

/-- The first edge of the horn over the interval does not. -/
theorem not_preserves_hornFirstEdge :
    ¬ PreservesLocallyCoCartesianEdges (𝟙 (Δ[1] : SSet.{u})) hornCollapse hornFirstEdge :=
  fun h => not_isLocallyCoCartesianEdge_hornCollapse (h _ (isLocallyCoCartesianEdge_id _))

/-- For a family that is a monomorphism every map keeps them: they are tested over one operation at
a time, and need not be coCartesian. -/
theorem preservesLocallyCoCartesianEdges_of_mono {A B S : SSet.{u}} (p : A ⟶ S) (q : B ⟶ S) [Mono q]
    (Φ : A ⟶ B) : PreservesLocallyCoCartesianEdges p q Φ :=
  fun _ _ => LocallyCoCartesianEdge.Sanity.isLocallyCoCartesianEdge_of_mono q _

/-- The identity keeps values and colimits. -/
theorem preservesValuesAndColimits_id {A S : SSet.{u + 1}} (p : A ⟶ S) :
    PreservesValuesAndColimits p p (𝟙 A) := by
  refine ⟨Category.id_comp p, preservesLocallyCoCartesianEdges_id p, fun s K _ d c hc => ?_⟩
  have e : fibreMap (q := p) (𝟙 A) (Category.id_comp p) s = 𝟙 _ := by
    rw [← cancel_mono (fibre p s).ι, fibreMap, SSet.Subcomplex.lift_ι, Category.comp_id,
      Category.id_comp]
  rw [e]
  exact SSet.mapsToColimit_of_isIso _ hc

/-- The larger element of two, as a map from a point, keeps edges and not colimits. -/
theorem not_preservesValuesAndColimits_topMap :
    ¬ PreservesValuesAndColimits (𝟙 (nerve TopPointMap.One.{u + 1} : SSet.{u + 1}))
      TopPointMap.toOne TopPointMap.topMap :=
  fun ⟨h, _, hc⟩ => TopPointMap.not_forall_preserves_fibreMap_topMap h hc

/-- The section through one of two parallel morphisms is a map over the interval that keeps
colimits on each point, yet it sends the only non-trivial operation to an edge that is no value. -/
theorem not_preservesValuesAndColimits_left :
    ¬ PreservesValuesAndColimits (𝟙 (nerve Two.{u + 1})) (nerveMap proj) left := by
  rintro ⟨-, hedges, -⟩
  let e : (nerve Two.{u + 1}) _⦋1⦌ := ComposableArrows.mk₁ twoHom
  have he : left.app _ e = edge WalkingParallelPairHom.left :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact not_isLocallyCoCartesianEdge_left (he ▸ hedges e (isLocallyCoCartesianEdge_id e))

/-- Composites of maps that keep values and colimits keep them. -/
theorem preservesValuesAndColimits_comp {A B C S : SSet.{u + 1}} {p : A ⟶ S} {q : B ⟶ S} {r : C ⟶ S}
    {Φ : A ⟶ B} {Ψ : B ⟶ C} (hΦ : PreservesValuesAndColimits p q Φ)
    (hΨ : PreservesValuesAndColimits q r Ψ) : PreservesValuesAndColimits p r (Φ ≫ Ψ) := by
  obtain ⟨h, hedges, hcolimits⟩ := hΦ
  obtain ⟨h', hedges', hcolimits'⟩ := hΨ
  refine ⟨by rw [Category.assoc, h', h], fun e he => hedges' _ (hedges e he),
    fun s K hK d c hc => ?_⟩
  have e : fibreMap (Φ ≫ Ψ) (by rw [Category.assoc, h', h]) s =
      fibreMap Φ h s ≫ fibreMap Ψ h' s := by
    simp only [← cancel_mono (fibre r s).ι, fibreMap, SSet.Subcomplex.lift_ι,
      SSet.Subcomplex.lift_ι_assoc, Category.assoc]
  rw [e]
  exact SSet.MapsToColimit.comp (hcolimits s K hK d c hc) fun c' hc' => hcolimits' s K hK _ c' hc'

/-- For monoidal infinity-categories, which are families over the operators of associative algebras,
a map over the operators that keeps locally coCartesian edges is a monoidal functor. -/
theorem isMonoidalFunctor_iff {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {f : A ⟶ B} :
    IsMonoidalFunctor p q f ↔ f ≫ q = p ∧ PreservesLocallyCoCartesianEdges p q f := by
  simp only [IsMonoidalFunctor, PreservesLocallyCoCartesianEdges,
    isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp,
    isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq]

/-! ## The trivial line -/

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  (Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ))
  {BG : Prestack k} (η : classifyingPoints k Hd ⟶ BG.obj)

omit [IsAlgClosed k] [CharZero k] in
/-- The trivial line is irreducible. -/
theorem simple_trivialLine : Simple (FDComod.trivialRep (k := k) Hd k) := by
  have : Nontrivial (FDComod.trivialRep (k := k) Hd k) := inferInstanceAs (Nontrivial k)
  exact FDComod.simple_of_forall_act_stable _ fun W _ => Ideal.eq_bot_or_top (K := k) W

omit [CharZero k] in
/-- Its highest weight is zero. -/
theorem isHighestWeight_trivialLine :
    Pd.IsHighestWeight (FDComod.trivialRep (k := k) Hd k) 0 := by
  refine ⟨⊤, ⟨by rw [finrank_top]; exact Module.finrank_self k, fun v _ => ?_⟩, fun v _ => ?_⟩
  · exact ⟨(⟨v, Submodule.mem_top⟩ : (⊤ : Submodule k (FDComod.trivialRep (k := k) Hd k))) ⊗ₜ
      Ideal.Quotient.mkₐ k Pd.borel 1, rfl⟩
  · rw [FDComod.mem_weightSpace]
    change v ⊗ₜ[k] Pd.torus 1 = _
    rw [map_one]
    rfl

omit [IsAlgClosed k] [IsProper X.hom] in
/-- The structure sheaf is given by it. -/
theorem isGivenByRepresentation_trivialLine :
    IsGivenByRepresentation X η 0
      (PowerRepresentation.ofComodule (FDComod.trivialRep (k := k) Hd k))
      (unitObject X (BG := BG) 0) :=
  isGivenByRepresentation_unitObject X η 0

omit [IsAlgClosed k] in
/-- The zero sheaf restricts to zero on the affine Grassmannian at a rational point. -/
theorem isConstant_fibreRestriction_zero (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    IsConstant (zeroModules k)
      (fibreRestriction (sectionObject H X (zeroModules k) _) rfl x) :=
  IsConstant.dmodPullback (s := zeroModules k) (by
    refine (Equiv.symm_apply_apply _ _).trans ?_
    change grassmannianParts k H X 0 ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫
      (zeroModules k).map = _
    rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd_assoc]) _

/-- Zero is not where the trivial representation goes. -/
theorem not_sendsTrivialToDelta_zero (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ¬ SendsTrivialToDelta P η (fun F => sectionObject H X (zeroModules k) F.1) := fun h => by
  obtain ⟨b, -, hb, -, hl⟩ := h _ _ (Module.finrank_self k) (fun _ => rfl)
    (isGivenByRepresentation_trivialLine η) rfl x
  obtain ⟨y, hy, he⟩ := exists_point_over _ b hb
  exact (isConstant_fibreRestriction_zero x).not_valueIsLine y (hl y (isChart_ground _ hy) he)

/-- Nor where the irreducible representations go. -/
theorem not_sendsIrreducibleToSimple_zero (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ¬ SendsIrreducibleToSimple P Pd η (fun F => sectionObject H X (zeroModules k) F.1) :=
  fun h => (h _ 0 _ simple_trivialLine (isHighestWeight_trivialLine Pd)
    (isGivenByRepresentation_trivialLine η) rfl x).2.2.2.1
      ((isConstant_fibreRestriction_zero x).isSupportedIn _)

/-! ## Perversity -/

/-- Zero is perverse on the Grassmannian of any number of points. -/
theorem sendsRepresentationsToPerverse_zero [SmoothOfRelativeDimension 1 X.hom] :
    SendsRepresentationsToPerverse η (fun F => sectionObject H X (zeroModules k) F.1) := by
  rintro n V ⟨σ, s⟩ - hM
  obtain rfl : σ = _ := hM
  exact LanglandsTheory.Grassmannian.isShiftedPerverse_zeroModules n

/-- **The degree is fixed**: for the trivial group an assignment with the sheaf `O[l]` over the
colour of `n + 1` points, and zero elsewhere, sends representations to perverse objects exactly for
`l = 0`. -/
theorem sendsRepresentationsToPerverse_iff {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X) {BG : Prestack k}
    (η : classifyingPoints k Hd ⟶ BG.obj) (n : ℕ) (l : ℤ) :
    SendsRepresentationsToPerverse η (singleColourSheaves X BG n l) ↔ l = 0 := by
  have key := singleColourSheaves_cases (X := X) (BG := BG) (n := n) (l := l)
    (P := fun m G => (∃ N, IsShift _ (-(m + 1 : ℤ)) G N ∧ IsPerverseOnGrassmannian N) ↔
      (m = n → l = 0)) ((exists_isShift_isPerverse_iff x).trans (by simp)) fun m hm G hG => ?_
  · exact ⟨fun h => (key n _ rfl).1 (h n _ _ (isGivenByRepresentation_unitObject X η n) rfl) rfl,
      fun hl m V F _ hM => (key m F hM).2 fun _ => hl⟩
  · have hz := LanglandsTheory.Grassmannian.isZeroVertex_of_isConstant_zeroModules hG
    have := Prestack.quasicategory_qcoh (grassmannianGerbe k k X m).deRham
    exact ⟨fun _ h => (hm h).elim, fun _ => ⟨G,
      LanglandsTheory.Grassmannian.isIteratedSuspension_self hz (m + 1),
      LanglandsTheory.Grassmannian.isPerverse_of_isZeroVertex hz fun _ y _ i _ =>
        hG.valueVanishes y i⟩⟩

/-- **The conditions on values hold together**: for the trivial group some half-twisted sheaves over
the tuples of colours send the representations to perverse objects, the irreducible ones to simple
crystals and the trivial one to the delta crystal. -/
theorem exists_values_trivialGroup (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ PUnit))
    {BG : Prestack k} (η : classifyingPoints k Hd ⟶ BG.obj) :
    ∃ f : (representationFamily X BG) _⦋0⦌ → (automorphicFamily k k X : SSet.{u + 1}) _⦋0⦌,
      (∀ F, (f F).1.1 = F.1) ∧ SendsRepresentationsToPerverse η (fun F => (f F).1) ∧
        SendsIrreducibleToSimple (TrivialGroup.borelTorus k) Pd η (fun F => (f F).1) ∧
        SendsTrivialToDelta (TrivialGroup.borelTorus k) η (fun F => (f F).1) := by
  choose M hσ hM using exists_isFreeAtRoots X
  refine ⟨fun F => M F.1, fun F => hσ _, fun n V F _ h => ?_, fun V μ F _ _ _ h x => ?_,
    fun V F _ _ _ h x => (hM _ 0 h).isDeltaAtUnit x⟩
  · exact (hM _ n h).exists_isShift_isPerverse (by omega)
  · obtain rfl : μ = 0 := Subsingleton.elim _ _
    exact (hM _ 0 h).isSimpleOfWeightAt x ((vertex_mem_fullSubcomplex_iff _).1 (M F.1).2)

open Classical in
/-- **The trivial line alone has to go to the delta crystal**: for the trivial group some sheaves
over the tuples of colours satisfy this condition and are zero wherever no such line is given. -/
theorem exists_sendsTrivialToDelta (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} (η : classifyingPoints k Hd ⟶ BG.obj) :
    ∃ f : (representationFamily X BG) _⦋0⦌ → (localHeckeSheaves k k X) _⦋0⦌,
      SendsTrivialToDelta (TrivialGroup.borelTorus k) η f ∧
        ∀ F, (∀ V : FDComod.{u, u} k Hd, Module.finrank k V = 1 → (∀ v, V.coact v = v ⊗ₜ[k] 1) →
          ¬ IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F) →
            f F = sectionObject k X (zeroModules k) F.1 := by
  choose M hσ hM using exists_isFreeAtRoots X
  refine ⟨fun F => if ∃ V : FDComod.{u, u} k Hd, Module.finrank k V = 1 ∧
      (∀ v, V.coact v = v ⊗ₜ[k] 1) ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F
      then (M F.1).1 else sectionObject k X (zeroModules k) F.1, fun V F h₁ h₂ h₃ => ?_,
    fun F h => if_neg fun ⟨V, h₁, h₂, h₃⟩ => h V h₁ h₂ h₃⟩
  exact (congrArg (fun G : (localHeckeSheaves k k X) _⦋0⦌ =>
    ∀ hG x, IsDeltaAtUnit (TrivialGroup.borelTorus k) G hG x) (if_pos ⟨V, h₁, h₂, h₃⟩)).mpr
      fun h x => (hM _ 0 h).isDeltaAtUnit x

open Classical in
/-- **Irreducible representations alone have to go to simple crystals**: for the trivial group some
sheaves satisfy this condition and are zero wherever no irreducible representation is given. -/
theorem exists_sendsIrreducibleToSimple (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ PUnit))
    {BG : Prestack k} (η : classifyingPoints k Hd ⟶ BG.obj) :
    ∃ f : (representationFamily X BG) _⦋0⦌ → (localHeckeSheaves k k X) _⦋0⦌,
      SendsIrreducibleToSimple (TrivialGroup.borelTorus k) Pd η f ∧
        ∀ F, (∀ V : FDComod.{u, u} k Hd, Simple V →
          ¬ IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F) →
            f F = sectionObject k X (zeroModules k) F.1 := by
  choose M hσ hM using exists_isFreeAtRoots X
  refine ⟨fun F => if ∃ V : FDComod.{u, u} k Hd, Simple V ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F
      then (M F.1).1 else sectionObject k X (zeroModules k) F.1, fun V μ F h₁ _ h₃ => ?_,
    fun F h => if_neg fun ⟨V, h₁, h₃⟩ => h V h₁ h₃⟩
  obtain rfl : μ = 0 := Subsingleton.elim _ _
  exact (congrArg (fun G : (localHeckeSheaves k k X) _⦋0⦌ =>
    ∀ hG x, IsSimpleOfWeightAt (TrivialGroup.borelTorus k) G hG x 0) (if_pos ⟨V, h₁, h₃⟩)).mpr
      fun h x => (hM _ 0 h).isSimpleOfWeightAt x ((vertex_mem_fullSubcomplex_iff _).1 (M F.1).2)

/-! ## Base colours -/

/-- The tuple of one colour of base kind with one label. -/
abbrev baseTuple : ComposableArrows FactorisationOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ (FactorisationOperad.single (FactorisationColour.whole 0 false))

omit [IsAlgClosed k] in
/-- Over a colour of base kind the algebras are not zero, if the curve has a rational point. -/
theorem unit_ne_zero_base (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    sectionObject H X (unitModules k) baseTuple ≠ sectionObject H X (zeroModules k) baseTuple := by
  intro h
  let R := algebraVertex (groundSemifree k)
  obtain ⟨w, -, hw⟩ := exists_point_baseColour (H := H) (X := X) baseTuple (0 : Fin 1) rfl
    (fun _ _ => trivial) R (testHom (CommAlgCat.ofHom (Algebra.ofId k _)) ≫ x)
  have e : (unitSection k).app _ R = (freeSection (PEmpty.elim : PEmpty.{u + 1} → ℤ)).app _ R := by
    have hs := eq_of_heq (Sigma.mk.inj h).2
    have hs' := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Subtype.val hs) _) w
    rw [← hw]
    exact hs'
  have e' := congrArg (fun t : SemifreeTuple k => ∀ a, Nonempty (t.obj a).basis)
    (congrArg tupleOf e)
  exact (Eq.mp e' (fun _ => ⟨PUnit.unit⟩) (show Fin _ from (0 : Fin 1))).elim PEmpty.elim

omit [IsAlgClosed k] in
/-- **Non-example**: the zero map is not the identity over the colours of base kind, although it
lies over the operators. -/
theorem not_isIdentityOnTuples_zero (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ¬ IsIdentityOnTuples (zeroSatakeMap H X BG) := fun h => by
  have hσ : tupleObject X (unitModules k) baseTuple ∈ (tupleSheaves X).obj _ := fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply]
    exact fun _ => rfl
  refine unit_ne_zero_base (H := H) x ?_
  refine ((BaseColoursSanity.automorphicPullback_unitObject _ hσ).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _).symm).trans ?_
  exact zeroSatakeMap_vertex BG _

/-! ## Satake functors -/

omit [IsAlgClosed k] in
/-- The zero map lies over the operators. -/
theorem zeroSatakeMap_over : zeroSatakeMap H X BG ≫ automorphicFamily.proj k H X =
    representationFamily.proj X BG :=
  zeroSatakeMap_proj H X BG

variable [SmoothOfRelativeDimension 1 X.hom]

/-- **Non-example**: the zero map is no Satake functor. -/
theorem not_isSatakeMap_zero (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ¬ IsSatakeMap P Pd η (zeroSatakeMap H X BG) := fun h => by
  have hu := h.2.2.2.2.1
  simp only [zeroSatakeMap_vertex] at hu
  exact not_sendsTrivialToDelta_zero P η x hu

/-- It fails three of the conditions: it is not the identity on tuples, and it takes neither the
irreducible representations to simple crystals nor the trivial one to the delta crystal. -/
theorem zeroSatakeMap_fails (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ¬ IsIdentityOnTuples (zeroSatakeMap H X BG) ∧
      ¬ SendsIrreducibleToSimple P Pd η (fun F => sectionObject H X (zeroModules k) F.1) ∧
      ¬ SendsTrivialToDelta P η (fun F => sectionObject H X (zeroModules k) F.1) ∧
      ¬ IsSatakeMap P Pd η (zeroSatakeMap H X BG) :=
  ⟨not_isIdentityOnTuples_zero x, not_sendsIrreducibleToSimple_zero P Pd η x,
    not_sendsTrivialToDelta_zero P η x, not_isSatakeMap_zero P Pd η x⟩

variable {P Pd η} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- A Satake functor keeps the colours, so its conditions on values are never empty. -/
theorem colour_eq (h : IsSatakeMap P Pd η S) (F : (representationFamily X BG) _⦋0⦌) :
    ((S ≫ (automorphicFamily k H X).ι).app _ F).1 = F.1 := by
  have e := NatTrans.congr_app h.1.choose (op ⦋0⦌)
  exact ConcreteCategory.congr_hom e F

/-- If a Satake functor exists, the highest weight of an irreducible representation of the dual
group is, with its sign, a dominant cocharacter of the group. -/
theorem isDominant_of_isSatakeMap (h : IsSatakeMap P Pd η S)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) {V : FDComod.{u, u} k Hd} (hV : Simple V)
    {F : (representationFamily X BG) _⦋0⦌}
    (hF : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F)
    {μ : Module.Dual ℤ Λ} (hμ : Pd.IsHighestWeight V μ) : P.IsDominant μ.toAddMonoidHom :=
  let hirreducible := h.2.2.2.1
  (hirreducible V μ F hV hμ hF ((colour_eq h F).trans hF.choose) x).1

/-- It takes the trivial line to a sheaf with a line among its values at every rational point. -/
theorem exists_valueIsLine (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (h : IsSatakeMap P Pd η S) :
    ∃ y, ValueIsLine (grassmannianGerbeAt (H := H) x)
      (fibreRestriction ((S ≫ (automorphicFamily k H X).ι).app _ (unitObject X (BG := BG) 0))
        (colour_eq h _) x) y := by
  obtain ⟨b, -, hb, -, hl⟩ := h.2.2.2.2.1 _ _ (Module.finrank_self k) (fun _ => rfl)
    (isGivenByRepresentation_trivialLine η) (colour_eq h _) x
  obtain ⟨y, hy, he⟩ := exists_point_over _ b hb
  exact ⟨y, hl y (isChart_ground _ hy) he⟩

/-- It takes the trivial line to the suspension of a perverse crystal on the Grassmannian of one
point. -/
theorem exists_perverse_loop (h : IsSatakeMap P Pd η S) :
    ∃ N, IsPerverse (grassmannianGerbe k H X 0) N ∧
      IsIteratedSuspension _ 1 N
        (grassmannianRestriction
          ((S ≫ (automorphicFamily k H X).ι).app _ (unitObject X (BG := BG) 0)) (colour_eq h _)) :=
  let ⟨N, hN, hp⟩ := h.2.2.1 0 _ _ (isGivenByRepresentation_trivialLine η) (colour_eq h _)
  ⟨N, hp, hN⟩

/-- It takes the algebras on the tuples to the algebras. -/
theorem app_tupleUnit (h : IsSatakeMap P Pd η S)
    (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (hσ : tupleObject X (unitModules k) σ ∈ (tupleSheaves X).obj _) :
    (S ≫ (automorphicFamily k H X).ι).app _
        ((representationPullback X BG).app _ ⟨tupleObject X (unitModules k) σ, hσ⟩) =
      sectionObject H X (unitModules k) σ :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app h.2.1 _) _).trans
    (BaseColoursSanity.automorphicPullback_unitObject σ hσ)

omit [SmoothOfRelativeDimension 1 X.hom] [IsAlgClosed k] [IsProper X.hom] in
/-- The sheaf `G` on the local Hecke space is the pullback of the crystal `M` on a power of the
curve: its value at a point is that of `M` at the tuple of the point. -/
def IsPullbackOfCrystal {n : ℕ} (G : (localHeckeSheaves k H X) _⦋0⦌)
    (M : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ w : (partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) G.1) _⦋0⦌,
    ∃ y : (Prestack.dgPoints (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌,
      (SatakeTheory.oneColourTuples X n false).app _ (((Prestack.dgPoints _).ι ≫ fst _ _).app _ y) =
          (pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toTuples k H X).app _ w ∧
        G.2.1.app _ w = Prestack.sectionValue _ M y

/-- On the crystals on the powers of the curve it is the pullback. -/
theorem isPullbackOfCrystal_app (h : IsSatakeMap P Pd η S) {n : ℕ}
    (M : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌) :
    IsPullbackOfCrystal ((S ≫ (automorphicFamily k H X).ι).app _
      ((representationPullback X BG).app _ ((SatakeTheory.crystalTuples X n).app _ M))) M := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h.2.1 (op ⦋0⦌))
    ((SatakeTheory.crystalTuples X n).app _ M)
  exact e ▸ BaseColoursSanity.exists_automorphicPullback_crystal M

/-- The value of an operation goes to the value of that operation: locally coCartesian edges, by
which it is linear over the sheaves on tuples and compatible with convolution, are kept. -/
theorem isLocallyCoCartesianEdge_app (h : IsSatakeMap P Pd η S)
    {e : (representationFamily X BG) _⦋1⦌}
    (he : IsLocallyCoCartesianEdge (representationFamily.proj X BG) e) :
    IsLocallyCoCartesianEdge (automorphicFamily.proj k H X) (S.app _ e) :=
  let ⟨_, hvalues, _⟩ := h.1
  hvalues e he

/-- It is continuous on the category over each colour. -/
theorem preservesSmallColimits_app (h : IsSatakeMap P Pd η S) :
    ∃ hover : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG,
      ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap S hover s) :=
  let ⟨hover, _, hcolimits⟩ := h.1
  ⟨hover, hcolimits⟩

/-- **The values of operations**: a Satake functor takes a section that consists of the values of
operations to such a section.  The first edge of a horn over the interval does not keep values, and
every map to a monomorphism does. -/
theorem preservesLocallyCoCartesianEdges_of_isSatakeMap :
    ¬ PreservesLocallyCoCartesianEdges (𝟙 (Δ[1] : SSet.{u})) hornCollapse hornFirstEdge ∧
      (∀ {A B T : SSet.{u}} (p : A ⟶ T) (q : B ⟶ T) [Mono q] (Φ : A ⟶ B),
        PreservesLocallyCoCartesianEdges p q Φ) ∧
      (IsSatakeMap P Pd η S → ∀ Φ : nerve FactorisationOperad.{u + 1} ⟶ representationFamily X BG,
        PreservesLocallyCoCartesianEdges (𝟙 _) (representationFamily.proj X BG) Φ →
          PreservesLocallyCoCartesianEdges (𝟙 _) (automorphicFamily.proj k H X) (Φ ≫ S)) :=
  ⟨not_preserves_hornFirstEdge, preservesLocallyCoCartesianEdges_of_mono,
    fun h _ hΦ e he => h.1.choose_spec.1 _ (hΦ e he)⟩

/-- **Values and colimits**: the composite of a Satake functor with a map that keeps both keeps
both.  The larger element of two keeps no colimits and one of two parallel edges no values. -/
theorem preservesValuesAndColimits_of_isSatakeMap :
    ¬ PreservesValuesAndColimits (𝟙 (nerve TopPointMap.One.{u + 1} : SSet.{u + 1}))
        TopPointMap.toOne TopPointMap.topMap ∧
      ¬ PreservesValuesAndColimits (𝟙 (nerve Two.{u + 1})) (nerveMap proj) left ∧
      (IsSatakeMap P Pd η S → ∀ {A : SSet.{u + 1}} (p : A ⟶ nerve FactorisationOperad.{u + 1})
        (Φ : A ⟶ representationFamily X BG),
        PreservesValuesAndColimits p (representationFamily.proj X BG) Φ →
          PreservesValuesAndColimits p (automorphicFamily.proj k H X) (Φ ≫ S)) :=
  ⟨not_preservesValuesAndColimits_topMap, not_preservesValuesAndColimits_left,
    fun h _ _ _ hΦ => preservesValuesAndColimits_comp hΦ h.1⟩

/-- **The degree is fixed**: `O[l]` is a value over the colour of `n + 1` points for the trivial
group exactly for `l = 0`, so a Satake functor takes representations to no other `O[l]`. -/
theorem eq_zero_of_app_eq {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X) {BG : Prestack k}
    (η : classifyingPoints k Hd ⟶ BG.obj) (n : ℕ) (l : ℤ) :
    (SendsRepresentationsToPerverse η (singleColourSheaves X BG n l) ↔ l = 0) ∧
      ∀ {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
        (P : HopfAlgebra.BorelTorus k k Λ) (Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ))
        (S : representationFamily X BG ⟶ (automorphicFamily k k X : SSet.{u + 1})),
        IsSatakeMap P Pd η S → ∀ V F, IsGivenByRepresentation X η n V F →
          (S ≫ (automorphicFamily k k X).ι).app _ F = singleColourSheaves X BG n l F → l = 0 := by
  refine ⟨sendsRepresentationsToPerverse_iff x η n l, fun P Pd S h V F hF e => ?_⟩
  have key : ∀ G, G = singleColourSheaves X BG n l F → ∀ hG, (∃ N, IsShift _ (-(n + 1 : ℤ))
      (grassmannianRestriction (n := n) G hG) N ∧ IsPerverseOnGrassmannian N) → l = 0 := by
    rintro _ rfl hG
    refine singleColourSheaves_cases (P := fun m G => m = n → (∃ N, IsShift _ (-(m + 1 : ℤ)) G N ∧
      IsPerverseOnGrassmannian N) → l = 0) (fun _ hN => ?_) (fun _ hm _ _ h => (hm h).elim) n F hG
      rfl
    have := (exists_isShift_isPerverse_iff x).1 hN
    omega
  exact key _ e _ (h.2.2.1 n V F hF ((colour_eq h F).trans hF.choose))

/-- It takes the trivial line to the simple crystal of weight zero at every rational point. -/
theorem isSimpleOfWeightAt_trivialLine (h : IsSatakeMap P Pd η S)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    IsSimpleOfWeightAt P
      ((S ≫ (automorphicFamily k H X).ι).app _ (unitObject X (BG := BG) 0)) (colour_eq h _) x
      (0 : Module.Dual ℤ Λ).toAddMonoidHom :=
  h.2.2.2.1 _ 0 _ simple_trivialLine (isHighestWeight_trivialLine Pd)
    (isGivenByRepresentation_trivialLine η) (colour_eq h _) x

/-! ## Morphisms -/

omit [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The identity is fully faithful on representations. -/
theorem isFullyFaithfulOnRepresentations_id :
    IsFullyFaithfulOnRepresentations η (𝟙 (representationFamily X BG)) := by
  intro V W F G _ _
  rw [SSet.hoFunctor.map_id]
  exact Function.bijective_id

open SSet.Truncated SSet.Truncated.HomotopyCategory in
/-- A simplicial set is not full in its product with the nerve of a category in which an object has
a second endomorphism. -/
theorem not_surjective_hoFunctor_lift {A : SSet.{u}} (x : A _⦋0⦌) {C : Type u} [SmallCategory C]
    {c : C} {g : c ⟶ c} (hg : g ≠ 𝟙 c) :
    ¬ Function.Surjective ((SSet.hoFunctor.map
      (lift (𝟙 A) (SSet.const (nerveEquiv.symm c) : A ⟶ nerve C))).toFunctor.map
        (X := .mk x) (Y := .mk x)) := by
  intro h
  let φ := (SSet.truncation 2).map (snd A (nerve C))
  let S := (SSet.truncation 2).map
    (lift (𝟙 A) (SSet.const (nerveEquiv.symm c) : A ⟶ nerve C))
  have hφ : mapHomotopyCategory S ⋙ descOfTruncation φ = (Functor.const _).obj c :=
    functor_ext (fun _ => rfl) fun y z e => ((descOfTruncation_map_homMk φ (e.map S)).trans
      (nerve.homEquiv_id (nerveEquiv.symm c))).trans
        ((Category.id_comp _).trans (Category.id_comp _)).symm
  let e := (Edge.id (X := (SSet.truncation 2).obj A) x).tensor (nerve.edgeMk g).toTruncated
  obtain ⟨f, hf⟩ := h (homMk e)
  exact hg ((nerve.homEquiv_edgeMk g).symm.trans <| (descOfTruncation_map_homMk φ e).symm.trans <|
    (congrArg (descOfTruncation φ).map hf).symm.trans <|
      (Functor.congr_hom hφ f).trans ((Category.id_comp _).trans (Category.id_comp _)))

/-- **Full and faithful**: a Satake functor takes two representations to isomorphic values at one
moving point only if they are isomorphic there.  A functor with values that have a further
automorphism is not full on representations. -/
theorem nonempty_iso_of_isSatakeMap {C : Type (u + 1)} [SmallCategory C] {c : C} {g : c ⟶ c}
    (hg : g ≠ 𝟙 c) :
    ¬ IsFullyFaithfulOnRepresentations η
        (lift (𝟙 (representationFamily X BG)) (SSet.const (nerveEquiv.symm c) : _ ⟶ nerve C)) ∧
      (IsSatakeMap P Pd η S → ∀ (V W : FDComod.{u, u} k Hd) F G,
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F →
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule W) G →
          ((SSet.hoFunctor.map S).toFunctor.obj (.mk F) ≅
            (SSet.hoFunctor.map S).toFunctor.obj (.mk G)) →
          Nonempty ((.mk F : SSet.hoFunctor.obj (representationFamily X BG)) ≅ .mk G)) := by
  refine ⟨fun h => not_surjective_hoFunctor_lift _ hg
    (h _ _ _ _ (isGivenByRepresentation_trivialLine η) (isGivenByRepresentation_trivialLine η)).2,
    fun h V W F G hF hG e => ?_⟩
  have hS := h.2.2.2.2.2.2
  let T := (SSet.hoFunctor.map S).toFunctor
  obtain ⟨f, hf⟩ := (hS V W F G hF hG).2 e.hom
  obtain ⟨g, hg⟩ := (hS W V G F hG hF).2 e.inv
  exact ⟨⟨f, g,
    (hS V V F F hF hF).1 ((T.map_comp f g).trans <| (congrArg₂ (· ≫ ·) hf hg).trans <|
      e.hom_inv_id.trans (T.map_id _).symm),
    (hS W W G G hG hG).1 ((T.map_comp g f).trans <| (congrArg₂ (· ≫ ·) hg hf).trans <|
      e.inv_hom_id.trans (T.map_id _).symm)⟩⟩

open CentralTwistFixtures RepresentationFamilyFixtures in
/-- **Faithful**: the value of the trivial line under a Satake functor has another endomorphism than
the identity, where the curve has a point.  The map that takes parallel maps to one map is full on
representations and not faithful. -/
theorem exists_ne_id_of_isSatakeMap :
    (∀ η₀ : classifyingPoints k Hd ⟶ (twoPoints k).obj, ¬ IsFullyFaithfulOnRepresentations η₀
      (identifyParallel (representationFamily (spectrum k) (twoPoints k)))) ∧
      (IsSatakeMap P Pd η S → ∀ t : Δ[0] ⟶ wholePartPoints X BG 0,
        t ≫ wholePartPoints.algebra X BG 0 = SSet.yonedaEquiv.symm (groundPoint k) →
          ∃ F, IsGivenByRepresentation X η 0
              (PowerRepresentation.ofComodule (FDComod.trivialRep (k := k) Hd k)) F ∧
            ∃ f : (SSet.hoFunctor.map S).toFunctor.obj (.mk F) ⟶
              (SSet.hoFunctor.map S).toFunctor.obj (.mk F), f ≠ 𝟙 _) := by
  refine ⟨fun η₀ h => ?_, fun h t ht => ?_⟩
  · obtain ⟨f, hf⟩ := exists_ne_id _ (LanglandsTheory.algebra_partVertex (k := k) true)
    exact hf ((h _ _ _ _ (isGivenByRepresentation_trivialLine η₀)
      (isGivenByRepresentation_trivialLine η₀)).1 (map_identifyParallel_eq _ f (𝟙 _)))
  · obtain ⟨f, hf⟩ := exists_ne_id t ht
    refine ⟨_, isGivenByRepresentation_trivialLine η, (SSet.hoFunctor.map S).toFunctor.map f,
      fun e => hf ?_⟩
    exact (h.2.2.2.2.2.2 _ _ _ _ (isGivenByRepresentation_trivialLine η)
      (isGivenByRepresentation_trivialLine η)).1 (e.trans (CategoryTheory.Functor.map_id _ _).symm)

open CentralTwistFixtures RepresentationFamilyFixtures LanglandsTheory in
/-- **Only on representations**: the idempotents of the value of a representation under a Satake
functor are the values of idempotents.  A map that is fully faithful on representations need not be
bijective on the maps from one to another sheaf at one moving point, nor on those back. -/
theorem exists_not_bijective_of_isSatakeMap :
    (∃ (D : SSet.{u + 1}) (T : representationFamily (spectrum k) (twoPoints k) ⟶ D),
      IsFullyFaithfulOnRepresentations (constantClassifying k Hd false) T ∧ ∃ V F G,
        IsGivenByRepresentation (spectrum k) (constantClassifying k Hd false) 0
          (PowerRepresentation.ofComodule V) F ∧ G.1 = wholeVertex 0 ∧
        ¬ Function.Bijective ((SSet.hoFunctor.map T).toFunctor.map (X := .mk F) (Y := .mk G)) ∧
        ¬ Function.Bijective ((SSet.hoFunctor.map T).toFunctor.map (X := .mk G) (Y := .mk F))) ∧
      (IsSatakeMap P Pd η S → ∀ (V : FDComod.{u, u} k Hd) F,
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F →
          ∀ e : (SSet.hoFunctor.map S).toFunctor.obj (.mk F) ⟶
            (SSet.hoFunctor.map S).toFunctor.obj (.mk F), e ≫ e = e →
              ∃ e' : (.mk F : SSet.hoFunctor.obj (representationFamily X BG)) ⟶ .mk F,
                e' ≫ e' = e' ∧ (SSet.hoFunctor.map S).toFunctor.map e' = e) := by
  refine ⟨?_, fun h V F hF e he => ?_⟩
  · obtain ⟨D, T, h⟩ := exists_not_bijective_degreeObject k Hd
    have hF :=
      isGivenByRepresentation_trivialLine (X := spectrum k) (constantClassifying k Hd false)
    exact ⟨D, T, fun _ _ F G hF hG => (h _ F hF).1 _ G hG, _, _, _, hF, rfl, (h _ _ hF).2⟩
  · have hS := h.2.2.2.2.2.2 V V F F hF hF
    obtain ⟨e', rfl⟩ := hS.2 e
    exact ⟨e', hS.1 (((SSet.hoFunctor.map S).toFunctor.map_comp _ _).trans he), rfl⟩

/-! ## The sign of the weight -/

/-- The crystal on the affine Grassmannian at `x` of a representation under a Satake functor. -/
abbrev crystalAt (h : IsSatakeMap P Pd η S) {V : FDComod.{u, u} k Hd}
    {F : (representationFamily X BG) _⦋0⦌}
    (hF : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :=
  fibreRestriction _ ((colour_eq h F).trans hF.choose) x

/-- The crystal `N` on the affine Grassmannian at `x` is not zero, but vanishes at every rational
point whose position is not `l`. -/
def LivesAtPosition (P : HopfAlgebra.BorelTorus k H Λ) {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (N : (Prestack.QCoh (ClassicalPrestack.deRham (grassmannianGerbeAt (H := H) x)) :
      SSet.{u + 1}) _⦋0⦌) (l : Λ →+ ℤ) : Prop :=
  ¬ IsSupportedIn _ N ∅ ∧ ∀ y m, IsSmoothQuasiFiniteChart _ 0 y →
    (deRhamPointObject (grassmannianGerbeAt x) y).obj.obj.HasPosition P m → m ≠ l →
      ∀ n, ValueVanishes _ N y n

/-- For a torus the simple crystal of weight `l` lives at the position `l`. -/
theorem livesAtPosition_of_isSimpleOfWeightAt {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hT : Function.Injective P.torus)
    {G : (localHeckeSheaves k H X) _⦋0⦌} {hG} {x : testScheme (CommAlgCat.of k k) ⟶ X} {l : Λ →+ ℤ}
    (h : IsSimpleOfWeightAt P G hG x l) : LivesAtPosition P (fibreRestriction G hG x) l := by
  have hle {m : Λ →+ ℤ} (h : P.DominanceLE m l) : m = l := by
    rwa [HopfAlgebra.BorelTorus.DominanceLE,
      HopfAlgebra.BorelTorus.positiveCoroots_eq_empty_of_injective hT,
      AddSubmonoid.closure_empty, AddSubmonoid.mem_bot, sub_eq_zero, eq_comm] at h
  obtain ⟨-, -, hs, hn, -⟩ := h
  refine ⟨fun he => hn fun d y hy _ => he d y hy fun _ h => h.elim, fun y m hy hm hne =>
    hs 0 y hy fun b hb hk => ⟨fun f => hne ?_⟩⟩
  obtain ⟨-, m', hm', hb⟩ := mem_pointsOver_orbitClosurePoints.1 hb
  exact LanglandsTheory.position_unique hT (LanglandsTheory.hasPosition_of_hom P m f.hom.hom hk hm)
    (hle hm' ▸ (mem_pointsOver_orbitPoints.1 hb).2)

/-- **The sign of the weight**: for a torus the crystal of the character `μ` of the dual torus lives
at the position `μ`, and not at `-μ`. -/
theorem livesAtPosition_crystalAt {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (h : IsSatakeMap P Pd η S) (hT : Function.Injective P.torus) {V : FDComod.{u, u} k Hd}
    (hV : Simple V) {μ : Module.Dual ℤ Λ} (hμ : Pd.IsHighestWeight V μ)
    {F : (representationFamily X BG) _⦋0⦌}
    (hF : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    LivesAtPosition P (crystalAt h hF x) μ.toAddMonoidHom :=
  livesAtPosition_of_isSimpleOfWeightAt hT (h.2.2.2.1 V μ F hV hμ hF _ x)

/-! ## The dual group and its classifying stack -/

/-- If there is a Satake functor, the coroot of a simple root of the group is a simple root of the
second group. -/
theorem exists_mem_simpleRoots (h : IsSatakeMap P Pd η S) {α : Λ} (hα : α ∈ P.simpleRoots) :
    ∃ l ∈ Pd.simpleRoots, P.IsCoroot α l.toAddMonoidHom := by
  obtain ⟨-, -, ⟨Q, Qd, rfl, rfl, hdual⟩, -⟩ := h.2.2.2.2.2.1
  exact HopfAlgebra.PinningSanity.IsDual.exists_mem_simpleRoots hdual hα

/-- The prestacks of two Satake functors for the same groups are equivalent. -/
theorem exists_equivalence (h : IsSatakeMap P Pd η S) {BG' : Prestack k}
    {η' : classifyingPoints k Hd ⟶ BG'.obj}
    {S' : representationFamily X BG' ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (h' : IsSatakeMap P Pd η' S') :
    ∃ e : BG ⟶ BG', InfinityCat.IsEquivalenceOver BG.proj BG'.proj e.hom.left := by
  obtain ⟨⟨-, -, -, hη⟩, -, -, -, hη'⟩ := And.intro h.2.2.2.2.2.1 h'.2.2.2.2.2.1
  obtain ⟨e, he, -⟩ := ClassifyingStackSanity.exists_equivalence hη hη'
  exact ⟨e, he⟩

omit [Algebra.FiniteType k H] in
/-- **Non-example**: two separate points are not the classifying stack of the dual group. -/
theorem not_isDualClassifyingStack_twoPoints :
    ¬ IsDualClassifyingStack P Pd (twoPointPrestack.ofClassifying k Hd false) :=
  fun ⟨_, _, _, h⟩ => ClassifyingStackSanity.not_isClassifyingStack_twoPoints k Hd h

/-- So no map from the representations over them is a Satake functor. -/
theorem not_isSatakeMap_twoPoints
    (S : representationFamily X (twoPointPrestack k) ⟶ (automorphicFamily k H X : SSet.{u + 1})) :
    ¬ IsSatakeMap P Pd (twoPointPrestack.ofClassifying k Hd false) S :=
  fun h => not_isDualClassifyingStack_twoPoints h.2.2.2.2.2.1

/-- **The stack is that of the dual group**: two separate points are not, whatever the groups, and
there is no Satake functor over them. -/
theorem not_isSatakeMap_ofClassifying :
    ¬ IsDualClassifyingStack P Pd (twoPointPrestack.ofClassifying k Hd false) ∧
      ∀ S : representationFamily X (twoPointPrestack k) ⟶ (automorphicFamily k H X : SSet.{u + 1}),
        ¬ IsSatakeMap P Pd (twoPointPrestack.ofClassifying k Hd false) S :=
  ⟨not_isDualClassifyingStack_twoPoints, not_isSatakeMap_twoPoints⟩

/-! ## Maps with the values of a Satake functor -/

/-- **Satake functors** are the maps with the values of one that are fully faithful on
representations. -/
theorem isSatakeMap_iff_hasSatakeValues :
    IsSatakeMap P Pd η S ↔ HasSatakeValues P Pd η S ∧ IsFullyFaithfulOnRepresentations η S := by
  simp only [IsSatakeMap, HasSatakeValues, and_assoc]

/-- **Non-example**: the zero map does not have these values. -/
theorem not_hasSatakeValues_zero (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ¬ HasSatakeValues P Pd η (zeroSatakeMap H X BG) := fun h => by
  have hu := h.2.2.2.2.1
  simp only [zeroSatakeMap_vertex] at hu
  exact not_sendsTrivialToDelta_zero P η x hu

/-- Nor does any map from the representations over two separate points. -/
theorem not_hasSatakeValues_twoPoints
    (S : representationFamily X (twoPointPrestack k) ⟶ (automorphicFamily k H X : SSet.{u + 1})) :
    ¬ HasSatakeValues P Pd (twoPointPrestack.ofClassifying k Hd false) S :=
  fun h => not_isDualClassifyingStack_twoPoints h.2.2.2.2.2

/-- A map with these values keeps the colours. -/
theorem colour_eq_of_hasSatakeValues (h : HasSatakeValues P Pd η S)
    (F : (representationFamily X BG) _⦋0⦌) :
    ((S ≫ (automorphicFamily k H X).ι).app _ F).1 = F.1 := by
  have e := NatTrans.congr_app h.1.choose (op ⦋0⦌)
  exact ConcreteCategory.congr_hom e F

/-- For a torus it takes the character `μ` of the dual torus to a crystal at the position `μ`, and
not at `-μ`. -/
theorem livesAtPosition_of_hasSatakeValues {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (h : HasSatakeValues P Pd η S) (hT : Function.Injective P.torus) {V : FDComod.{u, u} k Hd}
    (hV : Simple V) {μ : Module.Dual ℤ Λ} (hμ : Pd.IsHighestWeight V μ)
    {F : (representationFamily X BG) _⦋0⦌}
    (hF : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    LivesAtPosition P (fibreRestriction ((S ≫ (automorphicFamily k H X).ι).app _ F)
      ((colour_eq_of_hasSatakeValues h F).trans hF.choose) x) μ.toAddMonoidHom :=
  livesAtPosition_of_isSimpleOfWeightAt hT (h.2.2.2.1 V μ F hV hμ hF _ x)

section GLTwo

open HopfAlgebra PinningSanity BorelTorusSanity

variable (K : Type) [Field K] [IsAlgClosed K] [CharZero K]

/-- `GL₂` is its own Langlands dual, so its classifying stack is one of the dual group. -/
theorem exists_isDualClassifyingStack_glTwo :
    ∃ (BG : Prestack K) (η : classifyingPoints K (G K) ⟶ BG.obj),
      IsDualClassifyingStack (glTwo K) (transport (pinning K) selfDual).toBorelTorus η := by
  have hG := And.intro (LanglandsSatake.isReductive_glTwo K)
    (LanglandsSatake.connectedSpace_glTwo K)
  obtain ⟨BG, η, hη⟩ := ClassifyingStackSanity.exists_isClassifyingStack K (G K)
  exact ⟨BG, η, hG, hG, ⟨pinning K, transport (pinning K) selfDual, rfl, rfl, isDual_glTwo K⟩, hη⟩

/-- **Non-example**: when the coordinates of the second torus are exchanged, it is not its dual, as
the coroot of the simple root is no simple root. -/
theorem not_isDualClassifyingStack_swap {BG : Prestack K} (η : classifyingPoints K (G K) ⟶ BG.obj) :
    ¬ IsDualClassifyingStack (glTwo K) (transport (pinning K) selfDualSwap).toBorelTorus η := by
  rintro ⟨-, -, ⟨Q, Qd, hQ, hQd, ι, _, R, b, h, hR, hRd⟩, -⟩
  rw [hQ] at hR
  rw [hQd] at hRd
  exact not_isDual_swap K ⟨ι, ‹_›, R, b, h, hR, hRd⟩

/-- So two pinned connected reductive groups with dual tori need not be dual, and the classifying
stack of the second is not always that of the dual group of the first. -/
theorem exists_not_isDualClassifyingStack :
    ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra K H) (P : Pinning K H (ℤ × ℤ))
      (Pd : Pinning K H (Module.Dual ℤ (ℤ × ℤ))) (BG : Prestack K)
      (η : classifyingPoints K H ⟶ BG.obj), IsReductive K H ∧ ConnectedSpace (PrimeSpectrum H) ∧
        IsClassifyingStack K H η ∧ ¬ IsDualClassifyingStack P.toBorelTorus Pd.toBorelTorus η := by
  obtain ⟨BG, η, hη⟩ := ClassifyingStackSanity.exists_isClassifyingStack K (G K)
  exact ⟨G K, inferInstance, inferInstance, pinning K, transport (pinning K) selfDualSwap, BG, η,
    LanglandsSatake.isReductive_glTwo K, LanglandsSatake.connectedSpace_glTwo K, hη,
    not_isDualClassifyingStack_swap K η⟩

/-- **The tori are dual as those of dual groups**: for two pinned connected reductive groups with
dual tori that are not dual there is no Satake functor on any curve. -/
theorem exists_forall_not_isSatakeMap :
    ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra K H) (_ : Algebra.FiniteType K H)
      (P : Pinning K H (ℤ × ℤ)) (Pd : Pinning K H (Module.Dual ℤ (ℤ × ℤ))) (BG : Prestack K)
      (η : classifyingPoints K H ⟶ BG.obj), IsReductive K H ∧ ConnectedSpace (PrimeSpectrum H) ∧
        IsClassifyingStack K H η ∧ ¬ IsDualClassifyingStack P.toBorelTorus Pd.toBorelTorus η ∧
          ∀ {X : Over (Spec (CommRingCat.of K))} [IsProper X.hom]
            [SmoothOfRelativeDimension 1 X.hom]
            (S : representationFamily X BG ⟶ (automorphicFamily K H X : SSet.{1})),
            ¬ IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S := by
  obtain ⟨BG, η, hη⟩ := ClassifyingStackSanity.exists_isClassifyingStack K (G K)
  exact ⟨G K, inferInstance, inferInstance, inferInstance, pinning K,
    transport (pinning K) selfDualSwap, BG, η, LanglandsSatake.isReductive_glTwo K,
    LanglandsSatake.connectedSpace_glTwo K, hη, not_isDualClassifyingStack_swap K η,
    fun _ h => not_isDualClassifyingStack_swap K η h.2.2.2.2.2.1⟩

end GLTwo

section TorusFree

open HopfAlgebra Polynomial LanglandsSpectral

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

variable (K : Type) [Field K] [IsAlgClosed K] [CharZero K]

/-- **Non-example**: the group of two elements and the trivial group have the same root data, but
neither is the dual of the other, as the first is not connected. -/
theorem not_isDualClassifyingStack_twoElements :
    (∀ {BG : Prestack K} (η : classifyingPoints K K ⟶ BG.obj), ¬ IsDualClassifyingStack
      (Pinning.finite K PUnit (ZMod 2)).toBorelTorus
      (TrivialGroup.pinning K (Module.Dual ℤ PUnit)).toBorelTorus η) ∧
    ∀ {BG : Prestack K} (η : classifyingPoints K (AddMonoidAlgebra K (ZMod 2)) ⟶ BG.obj),
      ¬ IsDualClassifyingStack (TrivialGroup.pinning K PUnit).toBorelTorus
        (Pinning.finite K (Module.Dual ℤ PUnit) (ZMod 2)).toBorelTorus η :=
  ⟨fun _ h => Pinning.not_connectedSpace_finite h.1.2,
    fun _ h => Pinning.not_connectedSpace_finite h.2.1.2⟩

/-- **Non-example**: nor are the additive group, which is not reductive, and the trivial group. -/
theorem not_isDualClassifyingStack_additive :
    (∀ {BG : Prestack K} (η : classifyingPoints K K ⟶ BG.obj), ¬ IsDualClassifyingStack
      (Pinning.additive K PUnit).toBorelTorus
      (TrivialGroup.pinning K (Module.Dual ℤ PUnit)).toBorelTorus η) ∧
    ∀ {BG : Prestack K} (η : classifyingPoints K K[X] ⟶ BG.obj),
      ¬ IsDualClassifyingStack (TrivialGroup.pinning K PUnit).toBorelTorus
        (Pinning.additive K (Module.Dual ℤ PUnit)).toBorelTorus η :=
  ⟨fun _ h => RadicalSanity.not_isReductive_ga K h.1.1,
    fun _ h => RadicalSanity.not_isReductive_ga K h.2.1.1⟩

variable (X : Over (Spec (CommRingCat.of K))) [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- **The groups are connected**: there is no Satake functor for the group of two elements and the
trivial group, in either order. -/
theorem not_isSatakeMap_twoElements :
    (∀ {BG : Prestack K} (η : classifyingPoints K K ⟶ BG.obj), ¬ IsDualClassifyingStack
        (Pinning.finite K PUnit (ZMod 2)).toBorelTorus
        (TrivialGroup.pinning K (Module.Dual ℤ PUnit)).toBorelTorus η ∧
      ∀ S : representationFamily X BG ⟶
          (automorphicFamily K (AddMonoidAlgebra K (ZMod 2)) X : SSet.{1}),
        ¬ IsSatakeMap (Pinning.finite K PUnit (ZMod 2)).toBorelTorus
          (TrivialGroup.pinning K (Module.Dual ℤ PUnit)).toBorelTorus η S) ∧
    ∀ {BG : Prestack K} (η : classifyingPoints K (AddMonoidAlgebra K (ZMod 2)) ⟶ BG.obj),
      ¬ IsDualClassifyingStack (TrivialGroup.pinning K PUnit).toBorelTorus
          (Pinning.finite K (Module.Dual ℤ PUnit) (ZMod 2)).toBorelTorus η ∧
        ∀ S : representationFamily X BG ⟶ (automorphicFamily K K X : SSet.{1}),
          ¬ IsSatakeMap (TrivialGroup.pinning K PUnit).toBorelTorus
            (Pinning.finite K (Module.Dual ℤ PUnit) (ZMod 2)).toBorelTorus η S :=
  have h := not_isDualClassifyingStack_twoElements K
  ⟨fun η => ⟨h.1 η, fun _ hS => h.1 η hS.2.2.2.2.2.1⟩,
    fun η => ⟨h.2 η, fun _ hS => h.2 η hS.2.2.2.2.2.1⟩⟩

/-- **The groups are reductive**: there is no Satake functor for the additive group and the trivial
group, in either order. -/
theorem not_isSatakeMap_additive :
    (∀ {BG : Prestack K} (η : classifyingPoints K K ⟶ BG.obj), ¬ IsDualClassifyingStack
        (Pinning.additive K PUnit).toBorelTorus
        (TrivialGroup.pinning K (Module.Dual ℤ PUnit)).toBorelTorus η ∧
      ∀ S : representationFamily X BG ⟶ (automorphicFamily K K[X] X : SSet.{1}),
        ¬ IsSatakeMap (Pinning.additive K PUnit).toBorelTorus
          (TrivialGroup.pinning K (Module.Dual ℤ PUnit)).toBorelTorus η S) ∧
    ∀ {BG : Prestack K} (η : classifyingPoints K K[X] ⟶ BG.obj),
      ¬ IsDualClassifyingStack (TrivialGroup.pinning K PUnit).toBorelTorus
          (Pinning.additive K (Module.Dual ℤ PUnit)).toBorelTorus η ∧
        ∀ S : representationFamily X BG ⟶ (automorphicFamily K K X : SSet.{1}),
          ¬ IsSatakeMap (TrivialGroup.pinning K PUnit).toBorelTorus
            (Pinning.additive K (Module.Dual ℤ PUnit)).toBorelTorus η S :=
  have h := not_isDualClassifyingStack_additive K
  ⟨fun η => ⟨h.1 η, fun _ hS => h.1 η hS.2.2.2.2.2.1⟩,
    fun η => ⟨h.2 η, fun _ hS => h.2 η hS.2.2.2.2.2.1⟩⟩

end TorusFree

end LanglandsStatement.SatakeMapSanity

end
