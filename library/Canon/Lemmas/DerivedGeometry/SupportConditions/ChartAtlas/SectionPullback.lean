import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# The base change of a section to an affine

Let `s` be a section up to equivalence of a map `f : V ⟶ X` of prestacks and `x₀` a point of `X`
over a discrete algebra.  The base change of `s ≫ f` to the affine of `x₀` is that affine: it is
corepresented by a point over a discrete algebra whose point of the affine is initial as well.
It maps to the base change of `f`, and that map is a base change of `s`.

## Main results

* `DerivedGeometry.isPullback_pointFibreProductMap`: base change of fibre products with a point.
* `DerivedGeometry.Prestack.exists_discretePoint_section`: the point of the section.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry

section

variable {A B Y : SSet.{u}} (r : A ⟶ B) (φ : B ⟶ Y) (y : Y _⦋0⦌)

/-- The map of the fibre products with a point that is induced by a map of the sources. -/
def pointFibreProductMap :
    (pointFibreProduct (r ≫ φ) y : SSet.{u}) ⟶ (pointFibreProduct φ y : SSet.{u}) :=
  (isPullback_fibreProduct φ (altSlice.forget (SSet.const y : Δ[0] ⟶ Y))).lift
    ((pointFibreProduct (r ≫ φ) y).ι ≫ fst _ _ ≫ r) ((pointFibreProduct (r ≫ φ) y).ι ≫ snd _ _)
    (by
      simpa only [Category.assoc, pointFibreProduct] using
        (isPullback_fibreProduct (r ≫ φ) (altSlice.forget (SSet.const y : Δ[0] ⟶ Y))).w)

@[reassoc (attr := simp)]
theorem pointFibreProductMap_fst :
    pointFibreProductMap r φ y ≫ (pointFibreProduct φ y).ι ≫ fst _ _ =
      (pointFibreProduct (r ≫ φ) y).ι ≫ fst _ _ ≫ r :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem pointFibreProductMap_snd :
    pointFibreProductMap r φ y ≫ (pointFibreProduct φ y).ι ≫ snd _ _ =
      (pointFibreProduct (r ≫ φ) y).ι ≫ snd _ _ :=
  IsPullback.lift_snd _ _ _ _

/-- The map of fibre products with a point is a base change of the map of the sources. -/
theorem isPullback_pointFibreProductMap :
    IsPullback (pointFibreProductMap r φ y) ((pointFibreProduct (r ≫ φ) y).ι ≫ fst _ _)
      ((pointFibreProduct φ y).ι ≫ fst _ _) r := by
  refine IsPullback.of_right (h₁₂ := (pointFibreProduct φ y).ι ≫ snd _ _)
    (h₂₂ := φ) (v₁₃ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) ?_ ?_
    (isPullback_fibreProduct φ _).flip
  · rw [pointFibreProductMap_snd]
    exact (isPullback_fibreProduct (r ≫ φ) _).flip
  · simp only [pointFibreProductMap_fst, Category.assoc]

/-- The fibre product with a point is a left fibration over the source. -/
theorem leftFibrations_pointFibreProduct_fst [Quasicategory Y] :
    leftFibrations ((pointFibreProduct φ y).ι ≫ fst _ _) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_fibreProduct φ _).flip
    (altSlice.leftFibrations_forget _)

end

namespace Prestack

variable {k : Type u} [CommRing k] {X V : Prestack k}

/-- The projection of the base change of a map to an affine is a left fibration. -/
theorem leftFibrations_baseChangeProj [Quasicategory X.points] (f : V ⟶ X) (x : X.points _⦋0⦌) :
    leftFibrations (baseChangeProj f x) := by
  rw [baseChangeProj, ← Category.assoc]
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (leftFibrations_pointFibreProduct_fst _ _) V.2

/-- The projection of the base change of a map to an affine, through the affine. -/
theorem baseChangeProj_eq (f : V ⟶ X) (x : X.points _⦋0⦌) :
    ((pointFibreProduct (Hom.points f) x).ι ≫ snd _ _) ≫
        altSlice.forget (SSet.const x : Δ[0] ⟶ X.points) ≫ X.proj = baseChangeProj f x := by
  have h := (isPullback_fibreProduct (Hom.points f)
    (altSlice.forget (SSet.const x : Δ[0] ⟶ X.points))).w
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.proj) h.symm)).trans ?_
  rw [Category.assoc, Category.assoc, Hom.points_proj]
  rfl

/-- The map to the base change of `f` induced by a map to its source lies over animated
algebras. -/
theorem pointFibreProductMap_baseChangeProj (f : V ⟶ X) (s : X ⟶ V) (x : X.points _⦋0⦌) :
    pointFibreProductMap (Hom.points s) (Hom.points f) x ≫ baseChangeProj f x =
      baseChangeProj (s ≫ f) x := by
  refine (pointFibreProductMap_fst_assoc (Hom.points s) (Hom.points f) x V.proj).trans ?_
  exact congrArg (fun m ↦ (pointFibreProduct (Hom.points (s ≫ f)) x).ι ≫ fst _ _ ≫ m)
    (Hom.points_proj s)

variable [Quasicategory X.points] {f : V ⟶ X} {s : X ⟶ V}

/-- A section up to equivalence gives an equivalence of points. -/
theorem isEquivalence_points_of_section
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points)) :
    InfinityCat.IsEquivalence (Hom.points (s ≫ f)) := by
  obtain ⟨h, h₀, h₁, -, hh⟩ := hs.exists_invertibleTransformation
  have h : AreNaturallyEquivalent (Hom.points (s ≫ f)) (𝟙 X.points) := ⟨h, h₀, h₁, hh⟩
  exact ⟨inferInstance, inferInstance, 𝟙 _, by simpa using h.symm, by simpa using h⟩

/-- **The point of the section.**  The base change of a section to the affine of a point over a
discrete algebra is corepresented by a point over a discrete algebra, lying over an initial point
of that affine. -/
theorem exists_discretePoint_section
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (x₀ : DiscretePoint X.proj) :
    ∃ t : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt), IsStronglyInitial t.pt ∧
      IsStronglyInitial (((pointFibreProduct (Hom.points (s ≫ f)) x₀.pt).ι ≫ snd _ _).app _ t.pt) := by
  have := animatedAlgebras.quasicategory k
  let φ := Hom.points (s ≫ f)
  let σ := altSlice.forget (SSet.const x₀.pt : Δ[0] ⟶ X.points)
  let ψ := (pointFibreProduct φ x₀.pt).ι ≫ snd _ _
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hT := leftFibrations_baseChangeProj (s ≫ f) x₀.pt
  have := hT.innerFibration
  have := quasicategory_of_innerFibration (baseChangeProj (s ≫ f) x₀.pt)
  have := quasicategory_of_leftFibrations hσ
  obtain ⟨-, _, G, -, hG⟩ := id (isEquivalence_points_of_section hs)
  obtain ⟨hψ, j, -, hj⟩ := (leftFibrations.isCoCartesianFibration hσ)
    |>.exists_isEquivalence_lift_of_isPullback (isPullback_fibreProduct φ σ).flip
      (isEquivalence_points_of_section hs) hG.symm
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := X.points) x₀.pt
  obtain ⟨c, ht⟩ : ∃ c, IsStronglyInitial (X := (pointFibreProduct φ x₀.pt : SSet.{u + 1})) c :=
    ⟨_, hj.isStronglyInitial_app hid⟩
  have hι := hψ.isStronglyInitial_app ht
  obtain ⟨d⟩ := hid.nonempty_edge (ψ.app _ c)
  have hd : InfinityCat.IsInvertibleEdge ((d.map σ).map X.proj) :=
    ((hid.isInvertibleEdge hι d).map σ).map X.proj
  have htr : animatedAlgebras.IsTruncated 0
      ((baseChangeProj (s ≫ f) x₀.pt).app _ c) := by
    refine isTruncated_of_isFlat (((d.map σ).map X.proj).ofEq ?_ ?_)
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ hd).1 (isTruncated_discreteVertex x₀.R)
    · exact (congrArg (X.proj.app _) (SSet.yonedaEquiv_const x₀.pt)).trans x₀.over
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (baseChangeProj_eq (s ≫ f) x₀.pt)
        (op ⦋0⦌)) _
  obtain ⟨t, e, he⟩ := exists_discretePoint_of_isTruncated hT c htr
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct he
  obtain ⟨I'⟩ := IsInvertibleEdge.nonempty_invStruct (he.map ψ)
  exact ⟨t, ht.of_invStruct (I.ofEq rfl), hι.of_invStruct (I'.ofEq rfl)⟩

end Prestack

end DerivedGeometry
