/-
Khovanov homology over a ground ring through dotted cobordisms, proved.
-/
import Canon.BarNatan.DottedKob.Proofs.Assembly
import Canon.BarNatan.DottedKob.Proofs.Functoriality
import Canon.BarNatan.DottedKob.Proofs.OneSurroundings
import Canon.BarNatan.DottedKob.Statements
import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Bridge.Proofs.BarNatan.TriangleReadings
import Canon.Lemmas.BarNatan.Assembly.PlacedMovie
import Canon.Lemmas.BarNatan.DottedDisksDegree
import Canon.Lemmas.BarNatan.DottedSpan
import Canon.Lemmas.BarNatan.DottedTautologicalComplex
import Canon.Lemmas.BarNatan.DottedTraceEuler
import Canon.Lemmas.BarNatan.Ends.MovieMap
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.LinkDiagrams

/-!
# Khovanov homology over dotted cobordisms: proof

`BarNatan.dotted_khovanov_proved` proves `BarNatan.dotted_khovanov`.
-/

open CategoryTheory ChangeOfRings TensorProduct

noncomputable section

namespace BarNatan

-- The instance in the statement, where others for the same property are not imported.
attribute [local instance high] instAdditiveMapMat

/-- The dotted complex is an invariant planar algebra morphism, functorial in cobordisms.

Route: as in the source, the relations `S`, `T` and `4Tu` follow from the dotted ones
(`BarNatan.Cob3.lift_toDotl_eq_zero_of_mem_localGen`), and cutting necks reduces every cobordism to
disks with at most one dot (`BarNatan.Cob3Dotl.span_isDisks`), which stand for `v₊` and `v₋`
(`BarNatan.exists_khovanovCobIso`). The modified Theorems 1 and 2 are
`BarNatan.exists_planarAlgebra_morphism_dottedKhovanovComplex` with gradings and
`BarNatan.exists_planarAlgebra_morphism_dottedBracketComplex` without, the one on Euler
characteristics is `BarNatan.exists_universal_trace_eulerCharacteristic`, and the tautological
functor is compared in `BarNatan.nonempty_tautologicalComplexIso`.  Departure: functoriality is not
proved again over dotted cobordisms but carried there from the bracket by
`BarNatan.toDotted_movie_map_functorial`, and for the movies of tangles it is read off one link
diagram, next to the mirror image of the first tangle diagram, by
`BarNatan.exists_homotopy_of_mirrored`. -/
theorem dotted_khovanov_proved (R : Type) [CommRing R] :
    (∀ (k : ℕ) (O O' : Free ℤ (Cob3 k)) (f g : O ⟶ O'),
      sphereRel (O := O) (O' := O') f g ∨ torusRel (O := O) (O' := O') f g ∨
          fourTubeRel (O := O) (O' := O') f g →
        let L := Free.lift ℤ (Cob3.toDotl R k)
        L.map f = L.map g) ∧
    (let A := fun k => Skeleton (KomH (Mat_ (ShiftedDotted R k)))
      let A₁ := fun k => Skeleton (KomH (Mat_ (Cob3Dotl R k)))
      ∃ (F : ∀ k, Cob3l k ⥤ Cob3Dotl R k) (_ : ∀ k, (F k).Additive)
        (_ : (∀ k, Cob3.toCob3l k ⋙ F k = Cob3.toDotl R k) ∧ IsCanopolyMorphism F)
        (G : ∀ k, HomGrading (Cob3Dotl R k))
        (_ : ∀ (k : ℕ) (O O' : Smoothing k) (C : DottedCobordism O O'),
          Cob3Dotl.homMk R C ∈ (G k).homDeg _ _ C.deg) (B : PlanarAlgebraB A)
        (Φ : ∀ s, OrientedTangle s → A s.length) (B₁ : PlanarAlgebraB A₁)
        (Φ₁ : ∀ s, OrientedTangle s → A₁ s.length)
        (τ : ∀ s : List Bool,
          Preadditive.Trace (ShiftedDotted R s.length) (R ⊗[ℤ] SkeinModule s.length)),
      (∀ so : ∀ {s : List Bool} (Z : OrientedTangleDiagram s),
          LinearOrder (Fin Z.numCrossings → Bool),
        let Ψ := fun s : List Bool =>
          (F s.length).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)
        let K := fun {s} (Z : OrientedTangleDiagram s) =>
          (Ψ s).obj ((toKob s.length).obj (khovanovBracket Z Fin.instLinearOrder (so Z))).obj
        let φ {s} {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) : K X ⟶ K Y :=
          (Ψ s).map (m.map so).hom
        let w := fun {s} (Z : OrientedTangleDiagram s) => (Z.numPositive : ℤ) - Z.numNegative
        (∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
          (S S' : Knot.LinkCobordism F₀.link F₁.link) (m m' : Movie X Y)
          (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
          m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S' → S.IsotopicB S' →
            ∃ ε : ℤˣ,
              Nonempty (Homotopy ((Ψ []).map (m.map so).hom) (ε • (Ψ []).map (m'.map so).hom))) ∧
        (∀ (s : List Bool) (X Y : OrientedTangleDiagram s) (m m' : TangleMovie X Y),
          φ m ∈ CochainComplex.homDeg (Mat_.homDeg (G s.length).homDeg) (K X) (K Y)
            (m.degree + w X - w Y) ∧
          (FurtherNotions.PresentIsotopic m m' → ∃ ε : ℤˣ, Nonempty (Homotopy (φ m) (ε • φ m'))) ∧
          ∀ (s' : List Bool) (E : TangleContext s s'),
            ∃ M : TangleMovie (E.fill X) (E.fill Y), E.IsPlaced m M ∧ M.map so = E.fillMap so m) ∧
        ∀ (s : List Bool) (T : OrientedTangleDiagram s) (lo : LinearOrder (Fin T.numCrossings)),
          let x : OrientedTangle s := Quot.mk _ T
          let C := dottedKhovanovComplex R T lo (so T)
          Φ s x = toSkeleton ⟨C⟩ ∧
            Φ₁ s x = toSkeleton ⟨(toKobDotl R s.length).obj (khovanovBracket T lo (so T))⟩ ∧
            (τ s).mat.eulerCharacteristic C = 1 ⊗ₜ T.jones) ∧
      (∀ {d ks k} (D : PlanarArcDiagram (Fin d) ks k),
        (∀ Ω, B.op D (fun i => toSkeleton (C := KomH (Mat_ (ShiftedDotted R (ks i)))) ⟨Ω i⟩) =
          toSkeleton ⟨D.dottedComplexOp Ω⟩) ∧
        ∀ Ω, B₁.op D (fun i => toSkeleton (C := KomH (Mat_ (Cob3Dotl R (ks i)))) ⟨Ω i⟩) =
          toSkeleton ⟨D.dotlComplexOp Ω⟩) ∧
      B.IsTangleMorphism Φ ∧ B₁.IsTangleMorphism Φ₁ ∧
      ∀ s, (τ s).IsUniversal ∧ ∀ (O : Smoothing s.length) (m : ℤ) (r : R),
        (τ s).toFun (ShiftedDotted.of R O m) (r • 𝟙 (ShiftedDotted.of R O m)) =
          r ⊗ₜ ((LaurentPolynomial.T m : LaurentPolynomial ℤ) • SkeinModule.mk O)) ∧
    (∀ (k : ℕ) (O O' : Smoothing k),
      Submodule.span R {x : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O' |
        ∃ C : DottedCobordism O O', C.IsDisks ∧ x = Cob3Dotl.homMk R C} = ⊤) ∧
    let z : ℕ := 0
    ∀ O₀ : Smoothing z, IsEmpty O₀.Loop →
      let FO := (linearCoyoneda R (Cob3Dotl R z)).obj (Opposite.op (Cob3Dotl.of R O₀))
      let FR := (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) ⋙
        ModuleCat.extendScalars (Int.castRingHom R)
      (∃ e : Cob3.toDotl R z ⋙ FO ≅ Cob3.toCob3l z ⋙ FR,
        ∀ (O' : Smoothing z) (C : DottedCobordism O₀ O'), C.IsDisks →
          ∃ x ∈ (khovanovTQFT.obj ((Cob3.toCob3l z).obj O')).part C.deg,
            x = (Pi.single (Finset.univ.filter fun l : O'.Loop =>
              C.dots (Sum.inr (Sum.inr l)) = 1) 1 : Finset O'.Loop → ℤ) ∧
            e.hom.app O' (Cob3Dotl.homMk R (O := O₀) (O' := O') C) =
              (1 : R) ⊗ₜ[ℤ, Int.castRingHom R] x) ∧
      Nonempty (toKobDotl R z ⋙ (finiteLength (Mat_ (Cob3Dotl R z))).ι ⋙
          (Mat_.lift FO).mapHomologicalComplex (ComplexShape.up ℤ) ≅
        toKob z ⋙ kobLift FR ⋙ (finiteLength (ModuleCat R)).ι) := by
  have hfun := toDotted_movie_map_functorial R (isFunctorialUpToSign_of_readings hasReadings)
    fun _ _ F₀ F₁ S m J h => m.eulerDegree_eq_eulerCharacteristic_of_represents F₀ J F₁ S h
  have hsign : ∀ {k : ℕ} {K L : CochainComplex (Mat_ (Cob3Dotl R k)) ℤ} {f g : K ⟶ L},
      Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g)) →
        ∃ ε : ℤˣ, Nonempty (Homotopy f (ε • g)) := by
    rintro k K L f g (h | h)
    · exact ⟨1, by rwa [one_smul]⟩
    · exact ⟨-1, by rwa [Units.neg_smul, one_smul]⟩
  obtain ⟨B, Φ, B₁, Φ₁, hop, hΦ, hB, hB₁⟩ := exists_isTangleMorphism_dotted R
  choose τ hτ hτ₁ hχ using fun s : List Bool => exists_universal_trace_eulerCharacteristic R s
  refine ⟨lift_toDotl_map_eq_of_rel R, ⟨fun k => Cob3l.toDotted R k,
    fun k => Cob3l.toDotted_additive R k, ⟨toCob3l_comp_toDotted R, isCanopolyMorphism_toDotted R⟩,
    fun k => Cob3Dotl.homGrading R k, fun k O O' C => Cob3Dotl.homMk_mem_homGrading R C,
    B, Φ, B₁, Φ₁, τ, fun so => ⟨fun X Y F₀ F₁ S S' m m' J J' hm hm' hS =>
      hsign ((hfun so X Y F₀ F₁ S S' m m' J J' hm hm').2 hS), fun s X Y m m' => ⟨?_, fun h =>
        exists_homotopy_of_mirrored R (fun M M' hM hM' => (h _ M M' hM hM').areIsotopic) so,
      fun s' E => (E.exists_isPlaced m).imp fun M h => ⟨h.1, ?_⟩⟩,
      fun s T lo => ⟨(hΦ s T lo (so T)).1, (hΦ s T lo (so T)).2, hχ s T lo (so T)⟩⟩,
    hop, hB, hB₁, fun s => ⟨hτ s, hτ₁ s⟩⟩,
    fun k O O' => Cob3Dotl.span_isDisks R O O', fun O₀ hO₀ => ?_⟩
  · convert m.toDotted_map_mem_homDeg R so using 1
    ring_nf
  · rw [TangleMovie.map, TangleContext.fillMap]
    congr 1
    exact h.2
  obtain ⟨e, he⟩ := exists_khovanovCobIso R O₀ hO₀
  exact ⟨⟨e, fun O' C hC => ⟨_, hC.single_mem_statePart, rfl, he O' C hC⟩⟩,
    nonempty_tautologicalComplexIso R O₀⟩

end BarNatan

end
