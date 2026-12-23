import Canon.Lemmas.ComplementaryLemmas.MixedStratification.DerivedGluing
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.LineSequences
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.LineTwists
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.PointCategory
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.TwoStrata
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The mixed stratification of the projective line

The projective line is the flag variety of `SL₂`. Its Schubert cells are the point at infinity and
the affine line. Its mixed derived category is the bounded derived category of the
finite-dimensional graded modules `ComplementaryLemmas.LineReps k`, with the shift of the grading as Tate
twist. The constant sheaf of the point is twisted by `⟨1⟩` in this grading.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits DerivedCategory

universe w w' u

/-- Non-zero maps stay non-zero in the bounded derived category. -/
theorem single_map_ne_zero {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {X Y : A}
    {f : X ⟶ Y} (hf : f ≠ 0) : (Bounded.singleFunctor A 0).map f ≠ 0 := fun h =>
  hf ((singleFunctor A 0).map_injective
    ((congrArg (·.hom) h).trans ((singleFunctor A 0).map_zero _ _).symm))

section Derived

variable {k : Type*} [Field k] {A : Type*} [Category* A] [Abelian A] [Linear k A]
  [HasDerivedCategory A] {B : Type*} [Category* B] [Abelian B] [Linear k B] [HasDerivedCategory B]
  {js e : A ⥤ B} {jl jr i q : B ⥤ A} [js.Additive] [PreservesFiniteLimits js]
  [PreservesFiniteColimits js] [js.Linear k] [e.Additive] [PreservesFiniteLimits e]
  [PreservesFiniteColimits e] [jl.Additive] [PreservesFiniteLimits jl] [PreservesFiniteColimits jl]
  [jl.Linear k] [jr.Additive] [PreservesFiniteLimits jr] [PreservesFiniteColimits jr] [i.Additive]
  [PreservesFiniteLimits i] [PreservesFiniteColimits i] [i.Linear k] [q.Additive]
  [PreservesFiniteLimits q] [PreservesFiniteColimits q]
  (adjl : jl ⊣ js) [IsIso adjl.unit] (adjr : js ⊣ jr) [IsIso adjr.counit]
  (adje : e ⊣ q) (α : i ⟶ q) (β : q ⟶ jr) (w : ∀ V, α.app V ≫ β.app V = 0)
  (h : ∀ V, (ShortComplex.mk (α.app V) (β.app V) (w V)).ShortExact)
  (hc : ∀ V, IsIso (e.map (α.app V) ≫ adje.counit.app V)) (hi : ∀ V, IsZero (js.obj (i.obj V)))
  (hd : ∀ X, IsZero (e.obj X) → IsZero (js.obj X) → IsZero X)
  {T : ℤ → A ⥤ A} [∀ n, (T n).Additive] [∀ n, PreservesFiniteLimits (T n)]
  [∀ n, PreservesFiniteColimits (T n)] [∀ n, (T n).Linear k] {τ : ℤ → B ⥤ B}
  [∀ n, (τ n).Additive] [∀ n, PreservesFiniteLimits (τ n)] [∀ n, PreservesFiniteColimits (τ n)]
  (T₀ : T 0 ≅ 𝟭 A) (Tadd : ∀ m n, T (m + n) ≅ T m ⋙ T n) (τ₀ : τ 0 ≅ 𝟭 B)
  (τadd : ∀ m n, τ (m + n) ≅ τ m ⋙ τ n) (ej : ∀ n, T n ⋙ js ≅ js ⋙ τ n)
  (ei : ∀ n, τ n ⋙ i ≅ i ⋙ T n) {P : Bool → B} [∀ v, Projective (P v)]
  (hP : ∀ v, Function.Bijective fun c : k => c • 𝟙 (P v))
  (hτ : ∀ v n, n ≠ 0 → ∀ f : P v ⟶ (τ n).obj (P v), f = 0)
  (hgen : ∀ v, ObjectProperty.IsClassicalTriangulatedGenerator fun X : Bounded B =>
    ∃ n, Nonempty (X ≅ (mapBounded (τ n)).obj ((Bounded.singleFunctor B 0).obj (P v))))
  {V : B} {f : jr.obj (P true) ⟶ i.obj V} (hf : f ≠ 0)

/-- A commutative square of exact functors induces one of bounded derived categories. -/
def mapBoundedSquare {A B C D : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [Category* B] [Abelian B] [HasDerivedCategory B] [Category* C] [Abelian C]
    [HasDerivedCategory C] [Category* D] [Abelian D] [HasDerivedCategory D] {F : A ⥤ B}
    {G : B ⥤ D} {F' : A ⥤ C} {G' : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] [G'.Additive]
    [PreservesFiniteLimits G'] [PreservesFiniteColimits G'] (e : F ⋙ G ≅ F' ⋙ G') :
    mapBounded F ⋙ mapBounded G ≅ mapBounded F' ⋙ mapBounded G' :=
  have := comp_preservesFiniteLimits F G
  have := comp_preservesFiniteColimits F G
  (mapBoundedComp (Iso.refl (F ⋙ G))).symm ≪≫ mapBoundedComp e

/-- The mixed stratification of the bounded derived category of an abelian category `A` with two
strata, whose mixed derived categories are both the bounded derived category of `B`. -/
def derivedStrata : MixedStratification k (Bounded A) (fun _ : Bool => Bounded B) (· ≤ ·) :=
  have hb := bijective_mapBounded_map adjr adje α β w h hc hi
  have : (mapBounded i).Full := ⟨fun {X Y} => (hb X Y).2⟩
  have : (mapBounded i).Faithful := ⟨fun {X Y} => (hb X Y).1⟩
  have : IsIso (mapBoundedAdj adjl).unit := (mapBoundedAdj adjl).isIso_unit_of_iso
    ((mapBoundedComp (asIso adjl.unit)).symm ≪≫ mapBoundedId B)
  have : IsIso (mapBoundedAdj adjr).counit := (mapBoundedAdj adjr).isIso_counit_of_iso
    ((mapBoundedComp (asIso adjr.counit).symm).symm ≪≫ mapBoundedId B)
  gluedStrata (mapBoundedAdj adjl) (mapBoundedAdj adjr) (isZero_mapBounded hi)
    (essImage_mapBounded adjr adje α β w h hc hi hd)
    (T := fun n => mapBounded (T n)) (τ := fun n => mapBounded (τ n))
    (mapBoundedIso T₀ ≪≫ mapBoundedId A) (fun m n => mapBoundedComp (Tadd m n))
    (mapBoundedIso τ₀ ≪≫ mapBoundedId B) (fun m n => mapBoundedComp (τadd m n))
    (fun n => mapBoundedSquare (ej n)) (fun n => mapBoundedSquare (ei n))
    TStructure.t.onBounded (fun n _ h => le_mapDerivedCategory_obj (τ n) h)
    (fun n _ h => ge_mapDerivedCategory_obj (τ n) h)
    (E := fun v => (Bounded.singleFunctor B 0).obj (P v)) (fun v => single_mem_heart (P v))
    (fun v => bijective_smul_id_single (hP v))
    (fun v n _ h f => single_hom_map_eq_zero (τ n) (h.symm.imp_right (hτ v n)) f) hgen
    ⟨(Bounded.singleFunctor B 0).obj V, (mapBoundedSingleIso jr (P true)).hom ≫
      (Bounded.singleFunctor A 0).map f ≫ (mapBoundedSingleIso i V).inv, fun h =>
      single_map_ne_zero hf <| (cancel_mono (mapBoundedSingleIso i V).inv).1 <|
        (cancel_epi (mapBoundedSingleIso jr (P true)).hom).1 <|
          h.trans (comp_zero.symm.trans (_ ≫= zero_comp.symm))⟩

end Derived

variable (k : Type u) [Field k] [HasDerivedCategory.{w} (GradedSpaces k)]
  [HasDerivedCategory.{w'} (LineReps k)]

/-- The mixed stratification of the projective line by the point at infinity, `false`, and the
affine line, `true`. -/
def lineStratification :
    MixedStratification k (Bounded (LineReps k)) (fun _ : Bool => PointCategory k) (· ≤ ·) :=
  have hP : ¬ IsZero (gradedLine k 0) := fun h =>
    zero_ne_one (α := k) ((bijective_smul_id_gradedLine k 0).1 (h.eq_of_src _ _))
  derivedStrata (extendShriekAdj k) (openPartAdj k) (closedPartAdj k) (closedToHull k)
    (hullToStar k) (closedToHull_comp_hullToStar k) (shortExact_closedToHull k)
    (isIso_closedToHull_comp_counit k) (isZero_openPart_extendClosed k) (isZero_of_parts k)
    (lineTwistZero k) (lineTwistAdd k) (gradedTwistZero k) (gradedTwistAdd k) (openPartTwist k)
    (extendClosedTwist k) (P := fun v => gradedLine k (if v then 0 else -1))
    (fun _ => bijective_smul_id_gradedLine k _) (fun _ _ hn => gradedLine_hom_twist_eq_zero k hn)
    (fun _ => gradedLine_generates k _) (starToClosed_ne_zero k hP)

end ComplementaryLemmas
