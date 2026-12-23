/-
Khovanov homology over the integers, with its signs fixed, from the disoriented theory.
-/
import Canon.BarNatan.MovieMap.Proofs.Euler
import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Agreement
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AllReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AssemblySphere
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdStepReading
import Canon.Lemmas.BarNatan.MovieMapDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Assembly

/-!
# Integral values of link cobordisms

In the comparison of disoriented homology with Khovanov homology tensored with the Gaussian
integers the value of every cobordism between the links of frames is, up to one sign, the integral
map of a movie that presents it.  Its real part is therefore a map of Khovanov's integral groups
that has no sign left free: it depends only on the isotopy class of the cobordism, is the identity
for products, goes over stacks, has the degree of the Euler characteristic, and for tracks depends
only on the isotopy class of the isotopy in the 3-sphere.

## Main definitions

* `ClarkMorrisonWalker.IsIntegralValue`: the integral value of a cobordism between two frames.

## Main results

* `ClarkMorrisonWalker.exists_isIntegralValue`, `ClarkMorrisonWalker.IsIntegralValue.eq`: existence
  and uniqueness.
* `ClarkMorrisonWalker.IsIntegralValue.of_isotopicB`, `.cylinder`, `.stack`: the laws of a functor.
* `ClarkMorrisonWalker.IsIntegralValue.exists_sign`: it is, up to sign, the map of every movie.
* `ClarkMorrisonWalker.IsIntegralValue.map_khovanovHomologyPart_le`: its degree.
* `ClarkMorrisonWalker.IsIntegralValue.bijective`,
  `ClarkMorrisonWalker.IsIntegralValue.eq_of_isIsotopic_toSphere`: tracks.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct Manifold
open BarNatan (OrientedTangleDiagram Cob3l Movie khovanovTQFT GradedModuleCatB)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI)

namespace ClarkMorrisonWalker

/-! ### Maps defined over the integers -/

section real

variable {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]

/-- The real part of an element of an abelian group tensored with the Gaussian integers. -/
def realPart (M : Type) [AddCommGroup M] [Module ℤ M] : GaussianInt ⊗[ℤ] M →ₗ[ℤ] M :=
  (TensorProduct.lid ℤ M).toLinearMap ∘ₗ
    (AddMonoidHom.mk' (fun z : GaussianInt => z.re) fun _ _ => rfl).toIntLinearMap.rTensor M

theorem realPart_tmul (z : GaussianInt) (x : M) :
    realPart M (z ⊗ₜ x) = TensorProduct.lid ℤ M (z.re ⊗ₜ x) := rfl

theorem realPart_one_tmul (x : M) : realPart M ((1 : GaussianInt) ⊗ₜ x) = x :=
  (realPart_tmul 1 x).trans ((TensorProduct.lid ℤ M).apply_symm_apply x)

/-- The real part commutes with maps defined over the integers. -/
theorem realPart_baseChange (g : M →ₗ[ℤ] N) (t : GaussianInt ⊗[ℤ] M) :
    realPart N (g.baseChange GaussianInt t) = g (realPart M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul z x =>
    rw [LinearMap.baseChange_tmul, realPart_tmul, realPart_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul]
    exact (g.map_smul _ _).symm

/-- A map over the integers is determined by its extension to the Gaussian integers. -/
theorem baseChange_gaussianInt_injective :
    Function.Injective fun g : M →ₗ[ℤ] N => g.baseChange GaussianInt := fun g g' h =>
  LinearMap.ext fun x => by
    have := congrArg (fun G : GaussianInt ⊗[ℤ] M →ₗ[GaussianInt] GaussianInt ⊗[ℤ] N =>
      realPart N (G (1 ⊗ₜ x))) h
    simpa only [LinearMap.baseChange_tmul, realPart_one_tmul] using this

/-- The extension of a multiple is that multiple of the extension. -/
theorem baseChange_zsmul_apply (n : ℤ) (g : M →ₗ[ℤ] N) (t : GaussianInt ⊗[ℤ] M) :
    (n • g).baseChange GaussianInt t = n • g.baseChange GaussianInt t :=
  LinearMap.congr_fun (map_zsmul (AddMonoidHom.mk'
    (fun g : M →ₗ[ℤ] N => g.baseChange GaussianInt) LinearMap.baseChange_add) n g) t

/-- If a map is bijective over the Gaussian integers then it is so over the integers. -/
theorem bijective_of_baseChange_gaussianInt {g : M →ₗ[ℤ] N}
    (h : Function.Bijective (g.baseChange GaussianInt)) : Function.Bijective g := by
  refine ⟨fun x y e => ?_, fun y => ?_⟩
  · have : g.baseChange GaussianInt (1 ⊗ₜ x) = g.baseChange GaussianInt (1 ⊗ₜ y) := by
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, e]
    simpa only [realPart_one_tmul] using congrArg (realPart M) (h.1 this)
  · obtain ⟨t, ht⟩ := h.2 (1 ⊗ₜ y)
    exact ⟨realPart M t, by rw [← realPart_baseChange, ht, realPart_one_tmul]⟩

end real

/-! ### The integral value -/

/-- Comparisons of the disoriented complexes of drawn diagrams with their brackets. -/
def comparison (D : Canon.DrawnDiagram) :
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) D.drawing.isPlanar_ofLinkDiagram :=
  Canon.ClarkMorrisonWalker.exists_drawnComparison.choose D

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  {X Y Z : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {H : Knot.Frame Z.toCode}

variable (so) in
/-- **The integral value** of the cobordism `S` between the links of two frames: maps of
Khovanov's groups whose extensions to the Gaussian integers are the disoriented value of `S` in
the comparison of the two homologies. -/
def IsIntegralValue (F : Knot.Frame X.toCode) (G : Knot.Frame Y.toCode)
    (S : Knot.LinkCobordism F.link G.link)
    (g : ∀ r, khovanovValue r (recordBracket X so) →ₗ[ℤ] khovanovValue r (recordBracket Y so)) :
    Prop :=
  ∃ Φ : codeClass X ⟶ codeClass Y, S.toSlab.IsDisorientedValue F.toDrawing G.toDrawing Φ ∧
    ∀ r x, recordHomologyEquiv so comparison Y G r
        (((khHomologyFunctor GaussianInt gaussianI r).map (Diagram.PD.readClass (ω := gaussianI)
          (o := X.toCode.2) (o' := Y.toCode.2) Φ)).hom x) =
      (g r).baseChange GaussianInt (recordHomologyEquiv so comparison X F r x)

/-- A cobordism between frames that show their records has an integral value, up to sign the map
of any movie presenting it. -/
theorem exists_isIntegralValue_sign {S : Knot.LinkCobordism F.link G.link} {m : Movie X Y}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents F J G S) :
    ∃ ε : ℤˣ, IsIntegralValue so F G S fun r => (ε : ℤ) •
      (m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so r).hom := by
  have hread : ∀ {A B : OrientedTangleDiagram []} (σ : BarNatan.MovieStep A B), HasStepReading σ :=
    hasStepReading_of_thirdMove hasMoveStepReading_r3
  obtain ⟨⟨φ, hφ⟩, hclass⟩ := (stepValues_of_hasStepReading hread).movie m F J G S hm
  obtain ⟨Φ, hΦ, e⟩ := hclass φ hφ
  have hval : IsMovieValue m ((HomotopyCategory.quotient _ _).map φ) := ⟨⟨φ, hφ⟩, fun φ' hφ' => by
    obtain ⟨Φ', hΦ', e'⟩ := hclass φ' hφ'
    rw [e, e', hΦ.eq hΦ']⟩
  obtain ⟨ε, hε⟩ := exists_sign_recordHomologyEquiv so
    (κ := comparison) Canon.ClarkMorrisonWalker.exists_drawnComparison.choose_spec hm hclass hval
  have key : ∀ Ψ, (HomotopyCategory.quotient _ _).map φ = Ψ → ∀ r x,
      recordHomologyEquiv so comparison Y G r
          (((khHomologyFunctor GaussianInt gaussianI r).map Ψ).hom x) =
        ((ε : ℤ) • (m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so
          r).hom).baseChange GaussianInt (recordHomologyEquiv so comparison X F r x) := by
    rintro _ rfl r x
    exact (hε r x).trans (baseChange_zsmul_apply _ _ _).symm
  exact ⟨ε, Φ, hΦ, key _ e⟩

/-- A cobordism between frames that show their records has an integral value. -/
theorem exists_isIntegralValue (hX : X.IsPlaneRecord F) (hY : Y.IsPlaneRecord G)
    (S : Knot.LinkCobordism F.link G.link) : ∃ g, IsIntegralValue so F G S g := by
  obtain ⟨m, J, hm, -⟩ := BarNatan.exists_movie_represents F G
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 hX)
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 hY) S
  obtain ⟨ε, h⟩ := exists_isIntegralValue_sign hm
  exact ⟨_, h⟩

/-- The identity read acts as the identity. -/
theorem read_id_apply (r : ℤ)
    (x : (khHomologyFunctor GaussianInt gaussianI r).obj (recordClass X)) :
    ((khHomologyFunctor GaussianInt gaussianI r).map (Diagram.PD.readClass (ω := gaussianI)
      (o := X.toCode.2) (o' := X.toCode.2) (𝟙 (codeClass X)))).hom x = x := by
  refine (congrArg (fun Ψ => ((khHomologyFunctor GaussianInt gaussianI r).map Ψ).hom x)
    Diagram.PD.readClass_id).trans ?_
  exact congrArg (fun ψ => ψ.hom x) ((khHomologyFunctor GaussianInt gaussianI r).map_id _)

/-- A composite read acts as the composite. -/
theorem read_comp_apply (Φ : codeClass X ⟶ codeClass Y) (Ψ : codeClass Y ⟶ codeClass Z) (r : ℤ)
    (x : (khHomologyFunctor GaussianInt gaussianI r).obj (recordClass X)) :
    ((khHomologyFunctor GaussianInt gaussianI r).map (Diagram.PD.readClass (ω := gaussianI)
      (o := X.toCode.2) (o' := Z.toCode.2) (Φ ≫ Ψ))).hom x =
    ((khHomologyFunctor GaussianInt gaussianI r).map (Diagram.PD.readClass (ω := gaussianI)
        (o := Y.toCode.2) (o' := Z.toCode.2) Ψ)).hom
      (((khHomologyFunctor GaussianInt gaussianI r).map (Diagram.PD.readClass (ω := gaussianI)
        (o := X.toCode.2) (o' := Y.toCode.2) Φ)).hom x) := by
  refine (congrArg (fun Ψ => ((khHomologyFunctor GaussianInt gaussianI r).map Ψ).hom x)
    (Diagram.PD.readClass_comp Φ Ψ)).trans ?_
  erw [CategoryTheory.Functor.map_comp]
  rfl

namespace IsIntegralValue

variable {S S' : Knot.LinkCobordism F.link G.link}
  {g g' : ∀ r, khovanovValue r (recordBracket X so) →ₗ[ℤ] khovanovValue r (recordBracket Y so)}

/-- The integral value is unique. -/
theorem eq (h : IsIntegralValue so F G S g) (h' : IsIntegralValue so F G S g') : g = g' := by
  obtain ⟨Φ, hΦ, e⟩ := h
  obtain ⟨Φ', hΦ', e'⟩ := h'
  obtain rfl := hΦ.eq hΦ'
  refine funext fun r => baseChange_gaussianInt_injective
    (a₁ := g r) (a₂ := g' r) (LinearMap.ext fun t => ?_)
  obtain ⟨x, rfl⟩ := (recordHomologyEquiv so comparison X F r).surjective t
  exact (e r x).symm.trans (e' r x)

/-- Isotopic cobordisms have one value. -/
theorem of_isotopicB (h : IsIntegralValue so F G S g) (hS : S'.IsotopicB S) :
    IsIntegralValue so F G S' g :=
  let ⟨Φ, hΦ, e⟩ := h
  ⟨Φ, hΦ.of_isotopic (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS), e⟩

/-- A product has the identity as value. -/
theorem cylinder : IsIntegralValue so F F (Knot.LinkCobordism.cylinder F.link)
    fun _ => LinearMap.id := by
  refine ⟨𝟙 _, Canon.LinkCobordism.IsDisorientedValue.of_isCylinder
    (Knot.LinkCobordism.isCylinder_toSlab F.link) F.toDrawing, fun r x => ?_⟩
  refine Eq.trans ?_ (LinearMap.congr_fun LinearMap.baseChange_id _).symm
  exact congrArg _ (read_id_apply r x)

/-- A stack has the composite of the values of its parts. -/
theorem stack (h : IsIntegralValue so F G S g) {T : Knot.LinkCobordism G.link H.link}
    {k : ∀ r, khovanovValue r (recordBracket Y so) →ₗ[ℤ] khovanovValue r (recordBracket Z so)}
    (h' : IsIntegralValue so G H T k) :
    IsIntegralValue so F H (S.stack T) fun r => k r ∘ₗ g r := by
  obtain ⟨Φ, hΦ, e⟩ := h
  obtain ⟨Ψ, hΨ, e'⟩ := h'
  refine ⟨Φ ≫ Ψ, Knot.LinkCobordism.isDisorientedValue_stack hΦ hΨ, fun r x => ?_⟩
  refine (congrArg _ (read_comp_apply Φ Ψ r x)).trans ?_
  refine (e' r _).trans ((congrArg _ (e r x)).trans ?_)
  exact (LinearMap.congr_fun (LinearMap.baseChange_comp _ _) _).symm

/-- The integral value is, up to one sign, the map of every movie that presents a cobordism
isotopic to it. -/
theorem exists_sign (h : IsIntegralValue so F G S g) {m : Movie X Y}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents F J G S') (hS : S'.IsotopicB S) :
    ∃ ε : ℤˣ, ∀ r, g r = (ε : ℤ) •
      (m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so r).hom := by
  obtain ⟨ε, hε⟩ := exists_isIntegralValue_sign (so := so) hm
  exact ⟨ε, fun r => congrFun ((h.of_isotopicB hS).eq hε) r⟩

/-- The value moves the quantum degree by the Euler characteristic. -/
theorem map_khovanovHomologyPart_le (h : IsIntegralValue so F G S g) (hX : X.IsPlaneRecord F)
    (hY : Y.IsPlaneRecord G) (r j : ℤ) :
    (BarNatan.khovanovHomologyPart X Fin.instLinearOrder (so X) r j).map (g r) ≤
      BarNatan.khovanovHomologyPart Y Fin.instLinearOrder (so Y) r
        (j + AlgebraicTopology.eulerCharacteristic S.surface) := by
  obtain ⟨m, J, hm, -⟩ := BarNatan.exists_movie_represents F G
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 hX)
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 hY) S
  obtain ⟨ε, hε⟩ := h.exists_sign hm (Knot.LinkCobordism.IsotopicB.refl S)
  rw [← m.eulerDegree_eq_eulerCharacteristic_of_represents F J G S hm, hε r]
  rintro _ ⟨x, hx, rfl⟩
  exact zsmul_mem (m.khovanovHomologyPart_map_le so r j ⟨x, hx, rfl⟩) _

end IsIntegralValue

/-! ### Tracks -/

/-- The classes of movies form a functor that forgets loops of rotations. -/
theorem exists_isMovieFunctor_forgetsRotationLoops :
    ∃ cls, Canon.ClarkMorrisonWalker.IsMovieFunctor
        (fun X => Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI X.diagram) cls ∧
      Canon.ClarkMorrisonWalker.ForgetsRotationLoops cls := by
  have hthm := Canon.ClarkMorrisonWalker.disorientedKhovanov_functorial_proved
  obtain ⟨cls, hF⟩ := Canon.ClarkMorrisonWalker.exists_isMovieFunctor hthm.1
    (fun X Y T Φ h => (hthm.2.1 X Y T Φ h).1)
    fun X Y T T' Φ Φ' h h' e => (hthm.2.1 X Y T Φ h).2 T' Φ' h' e
  obtain ⟨κ, hκ⟩ := Canon.ClarkMorrisonWalker.exists_drawnComparison
  exact ⟨cls, hF, (hF.swingsAgree Canon.LinkHomology.multipliesAtColumns_windingCycle
    (Canon.ClarkMorrisonWalker.exists_isNormalisedStep_of_isMovieStep hκ
      (Canon.ClarkMorrisonWalker.exists_isLiftUpToUnit_and_hasValueOne hκ))
    hthm.1).forgetsRotationLoops hF⟩

/-- The value of the track of an isotopy off the pole is that of the classes of movies. -/
theorem cls_trackHom_eq
    {cls : ∀ X Y : Canon.DrawnDiagram, (X.link ⟶ Y.link) →
      (X.disorientedKh (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI X.diagram)
        ⟶ Y.disorientedKh (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI
          Y.diagram))}
    (hF : Canon.ClarkMorrisonWalker.IsMovieFunctor _ cls) {A B : Canon.DrawnDiagram}
    {T : Canon.LinkCobordism A.link B.link}
    {f : Canon.SphereIsotopy A.link.toSphereLink B.link.toSphereLink} (hT : T.IsTrackOf f) {Φ : _}
    (hΦ : T.IsDisorientedValue A.drawing B.drawing Φ) :
    cls A B (Canon.SphereIsotopy.trackHom f (Canon.SphereIsotopy.avoidsPole_of_isTrackOf hT)) =
      Φ := by
  have hf := Canon.SphereIsotopy.avoidsPole_of_isTrackOf hT
  obtain ⟨T', J, φ, hiso, hφ, rfl⟩ := hΦ
  have hmid := (Canon.SphereIsotopy.exists_isTrackOf hf.middle
    (Canon.SphereIsotopy.restsNearEnds_middle f)).choose_spec
  exact hF.eq_of_isMovieClass _ _ _ T' _
    ((Canon.SphereIsotopy.isIsotopicRelBoundary_middle hT hmid).symm.trans hiso) ⟨J, φ, hφ, rfl⟩

namespace IsIntegralValue

variable {S S' : Knot.LinkCobordism F.link G.link}
  {g g' : ∀ r, khovanovValue r (recordBracket X so) →ₗ[ℤ] khovanovValue r (recordBracket Y so)}

/-- The value of a track is bijective. -/
theorem bijective (h : IsIntegralValue so F G S g) (hS : S.IsTrack) (r : ℤ) :
    Function.Bijective (g r) := by
  obtain ⟨Φ, hΦ, e⟩ := h
  obtain ⟨cls, hF, -⟩ := exists_isMovieFunctor_forgetsRotationLoops
  obtain ⟨f, hf⟩ := hS.isTrack_toSlab
  have he := cls_trackHom_eq hF (A := F.drawnDiagram) (B := G.drawnDiagram) hf hΦ
  have : IsIso Φ := by
    have hi := Canon.SphereIsotopy.isIso_trackHom (Canon.SphereIsotopy.avoidsPole_of_isTrackOf hf)
    obtain ⟨u, h₁, h₂⟩ := hi.out
    obtain rfl := he
    refine ⟨⟨cls G.drawnDiagram F.drawnDiagram u, ?_, ?_⟩⟩
    · exact (hF.map_comp F.drawnDiagram G.drawnDiagram F.drawnDiagram _ u).symm.trans
        ((congrArg (cls F.drawnDiagram F.drawnDiagram) h₁).trans (hF.map_id _))
    · exact (hF.map_comp G.drawnDiagram F.drawnDiagram G.drawnDiagram u _).symm.trans
        ((congrArg (cls G.drawnDiagram G.drawnDiagram) h₂).trans (hF.map_id _))
  have hiso : IsIso ((khHomologyFunctor GaussianInt gaussianI r).map
      (Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2) Φ)) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ (isIso_readClass Φ)
  refine bijective_of_baseChange_gaussianInt ?_
  have hb := (recordHomologyEquiv so comparison Y G r).bijective.comp
    ((@ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _ _ hiso).comp
      (recordHomologyEquiv so comparison X F r).symm.bijective)
  convert hb using 1
  funext t
  obtain ⟨x, rfl⟩ := (recordHomologyEquiv so comparison X F r).surjective t
  exact (e r x).symm.trans (congrArg _ (congrArg _
    ((recordHomologyEquiv so comparison X F r).symm_apply_apply x).symm))

/-- Two tracks whose isotopies are isotopic in the 3-sphere have one value. -/
theorem eq_of_isIsotopic_toSphere {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {f f' : Knot.Link.Isotopy L L'}
    (h : IsIntegralValue so F G S g) (h' : IsIntegralValue so F G S' g') (hS : S.IsTrackOf f)
    (hS' : S'.IsTrackOf f') (e : Fin n ≃ Fin F.n) (he : ∀ i s, L i s = F.link (e i) s)
    (e' : Fin n ≃ Fin G.n) (he' : ∀ i s, L' i s = G.link (e' i) s)
    (hff : f.toSphere.IsIsotopic f'.toSphere) : g = g' := by
  obtain ⟨Φ, hΦ, hg⟩ := h
  obtain ⟨Φ', hΦ', hg'⟩ := h'
  obtain ⟨cls, hF, hloop⟩ := exists_isMovieFunctor_forgetsRotationLoops
  have hren : ∀ {T : Knot.LinkCobordism F.link G.link} {u : Knot.Link.Isotopy L L'},
      T.IsTrackOf u → T.toSlab.IsTrackOf
        (u.spaceTrackIsotopy.renumber (A' := F.drawnDiagram.link.toSphereLink)
          (B' := G.drawnDiagram.link.toSphereLink) e.symm
          (fun j => funext fun t => congrArg (fun q => (Canon.toSphereThree q).1)
            ((congrArg (fun j => F.link j (2 * Real.pi * t)) (e.apply_symm_apply j).symm).trans
              (he _ _).symm)) e'
          fun j => funext fun t => congrArg (fun q => (Canon.toSphereThree q).1)
            (he' j (2 * Real.pi * t))) :=
    fun hT => hT.toSlab_of_curve _ e.symm fun _ => rfl
  have hiso := (Canon.SphereIsotopy.IsIsotopic.castEnds
    (Knot.Link.Isotopy.isIsotopic_toSphereIsotopy hff)
    (Knot.Link.toSphereLink_associatedSphereLink L)
    (Knot.Link.toSphereLink_associatedSphereLink L'))
  have hv := cls_trackHom_eq hF (A := F.drawnDiagram) (B := G.drawnDiagram) (hren hS) hΦ
  have hv' := cls_trackHom_eq hF (A := F.drawnDiagram) (B := G.drawnDiagram) (hren hS') hΦ'
  have : Φ = Φ' := by
    rw [← hv, ← hv']
    exact hF.cls_eq_of_isIsotopic hloop _ _
      (hiso.renumber (A' := F.drawnDiagram.link.toSphereLink)
        (B' := G.drawnDiagram.link.toSphereLink) e.symm _ e' _)
  subst this
  exact eq (S := S) ⟨Φ, hΦ, hg⟩ ⟨Φ, hΦ, hg'⟩

end IsIntegralValue

end ClarkMorrisonWalker

end
