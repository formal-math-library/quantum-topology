/-
Objects that are summands of the values of an exact functor at compact objects.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.CategoryTheory.Triangulated.EndomorphismFibres
import Canon.Lemmas.CategoryTheory.Triangulated.ThickValues
import Canon.Lemmas.CategoryTheory.Triangulated.ValuesFromCharts
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Values of compact objects from bounds on charts and frames

Let `e ⊣ c ⊣ d` be exact functors between triangulated categories with t-structures as in
`ValuesFromCharts`, let `e` be fully faithful and `c` fully faithful on maps to compact objects, and
let `Q` arise from a shift by repeated fibres of endomorphisms of nonzero degree.  Then bounded
objects with resolutions on both sides whose endomorphisms of nonzero degree are nilpotent are
summands of the values of `c` at compact objects.

## Main results

* `CategoryTheory.Adjunction.nonempty_iso_of_bijective_map`: objects at which the two adjoints of
  a functor agree.
* `CategoryTheory.Triangulated.exists_retract_of_frames`
-/

universe w v v' u u'

namespace CategoryTheory

open Limits Pretriangulated

/-- Let `e ⊣ c ⊣ d` and let `e` be fully faithful.  The two adjoints agree at an object if `c` is
fully faithful on maps to the value of `e`. -/
theorem Adjunction.nonempty_iso_of_bijective_map {C D : Type*} [Category* C] [Category* D]
    {e : D ⥤ C} {c : C ⥤ D} {d : D ⥤ C} (adj : e ⊣ c) [IsIso adj.unit] (adj' : c ⊣ d) {P : D}
    (h : ∀ G, Function.Bijective (c.map : (G ⟶ e.obj P) → (c.obj G ⟶ c.obj (e.obj P)))) :
    Nonempty (e.obj P ≅ d.obj P) := by
  let θ : e.obj P ⟶ d.obj P := adj'.homEquiv _ _ (inv (adj.unit.app P))
  have hθ (G : C) : Function.Bijective fun f : G ⟶ e.obj P => f ≫ θ := by
    have h1 : (fun f : G ⟶ e.obj P => f ≫ θ) = adj'.homEquiv G P ∘
        (fun f : c.obj G ⟶ c.obj (e.obj P) => f ≫ inv (adj.unit.app P)) ∘ c.map :=
      funext fun f => (adj'.homEquiv_naturality_left f _).symm
    rw [h1]
    exact (adj'.homEquiv G P).bijective.comp (Function.Bijective.comp
      ⟨fun f g h => (cancel_mono _).1 h, fun g => ⟨g ≫ adj.unit.app P, by simp⟩⟩ (h G))
  have := isIso_of_yoneda_map_bijective θ hθ
  exact ⟨asIso θ⟩

namespace Triangulated

open CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C] {ι : Type w} (G : ι → C)
  (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] [IsTriangulated B]
  [HasCoproducts.{w} B]
  {e : B ⥤ C} {c : C ⥤ B} [c.CommShift ℤ] [c.IsTriangulated] {d : B ⥤ C}
  (adj : e ⊣ c) [IsIso adj.unit] (adj' : c ⊣ d)
  (hff : ∀ F, factorsFiniteSums.{w} C F → ∀ G, Function.Bijective (c.map : (G ⟶ F) → _))
  {s : TStructure C} {t : TStructure B}
  -- charts
  {W : Type*} {D : W → Type*} [∀ w, Category* (D w)] [∀ w, Preadditive (D w)]
  [∀ w, HasZeroObject (D w)] [∀ w, HasShift (D w) ℤ] [∀ w (n : ℤ), (shiftFunctor (D w) n).Additive]
  [∀ w, Pretriangulated (D w)] {r : ∀ w, C ⥤ D w} [∀ w, (r w).CommShift ℤ]
  [∀ w, (r w).IsTriangulated] {g : ∀ w, D w ⥤ C} (hr : ∀ w, r w ⊣ g w)
  {τ : ∀ w, TStructure (D w)} (hle : ∀ w n X, s.le n X → (τ w).le n ((r w).obj X))
  (hge : ∀ w n X, s.ge n X → (τ w).ge n ((r w).obj X)) {I : ∀ w, ObjectProperty (D w)}
  (hI : ∀ w X, (τ w).ge 0 X → ∃ (E Y : D w) (f : X ⟶ E) (p : E ⟶ Y) (q : Y ⟶ X⟦(1 : ℤ)⟧),
    I w E ∧ (τ w).ge 0 E ∧ (τ w).ge 0 Y ∧ Triangle.mk f p q ∈ distTriang (D w))
  -- compact objects are bounded and supported on finitely many charts
  (hsupp : ∀ E, factorsFiniteSums.{w} C E →
    (∃ l : Finset W, ∀ Z, jointKernel r l Z → ∀ f : E ⟶ Z, f = 0) ∧
      ∃ n, ∀ Z, s.le n Z → ∀ f : E ⟶ Z, f = 0)
  -- direct images of injective objects have bounded localisations
  {b₅ : ℤ} (hloc : ∀ l w E, I w E → ∃ (K F : C) (f : K ⟶ (g w).obj E) (p : (g w).obj E ⟶ F)
    (q : F ⟶ K⟦(1 : ℤ)⟧), jointKernel r l K ∧ (jointKernel r l).rightOrthogonal F ∧ s.le b₅ F ∧
      Triangle.mk f p q ∈ distTriang C)
  -- the functor `Q` of frames
  (Q : C ⥤ C) [Q.CommShift ℤ] [Q.IsTriangulated] {b₀ b₂ b₃ : ℤ}
  (hQN : ∀ N, ∃ N', Nonempty (N' ≅ N⟦b₀⟧) ∧ Relation.ReflTransGen IsEndFibre N' (Q.obj N))
  (hQ : ∀ F, s.ge 0 F → s.ge (-b₂) (Q.obj F))
  (hQ' : ∀ (N F : C) (i₀ : ℤ), (∀ i ≥ i₀, ∀ u : N ⟶ F⟦i⟧, u = 0) →
    ∀ i ≥ i₀ + b₃, ∀ u : Q.obj N ⟶ F⟦i⟧, u = 0)
  {L : Type*} (p : L → Finset W) (hp : ∀ l, ∃ i, jointKernel r (p i) ≤ jointKernel r l)
  (hdim : ∀ i, ∃ m : ℤ, ∀ N F, s.ge 0 N → s.le 0 F → ∀ j ≥ m,
    ∀ u : (toPart r (p i)).obj (Q.obj N) ⟶ (toPart r (p i)).obj (F⟦j⟧), u = 0)
  (hcap : ∀ i F, factorsFiniteSums.{w} C F → ∀ (n : ℤ) (X Z : C) (f : X ⟶ F) (g : F ⟶ Z)
    (h : Z ⟶ X⟦(1 : ℤ)⟧), s.le n X → s.ge (n + 1) Z → Triangle.mk f g h ∈ distTriang C →
      ∃ (K : C) (κ : K ⟶ Q.obj X)
        (σ : (toPart r (p i)).obj (Q.obj X) ⟶ (toPart r (p i)).obj K),
        factorsFiniteSums.{w} C K ∧ σ ≫ (toPart r (p i)).map κ = 𝟙 _)
  -- bounds for the adjoint functors
  {b b₁ : ℤ} (he : ∀ M, t.le 0 M → s.le b (e.obj M)) (hc : ∀ F, s.le 0 F → t.le b₁ (c.obj F))
  -- bounded objects with resolutions
  {R : ObjectProperty B} [R.IsTriangulated] [R.IsClosedUnderIsomorphisms]
  (hR : ∀ X, R X → ∀ m ≠ 0, ∀ φ : ShiftedHom X X m, ∃ n, φ.pow n = 0)
  (hR' : ∀ M, R M → ∃ n m, t.le n M ∧ t.ge m M)
  (hcK : ∀ K, factorsFiniteSums.{w} C K → R (c.obj K))
  (hres : HasResolutions t (fun P => factorsFiniteSums.{w} B P ∧ t.le 0 P) R)
  (hres' : ∀ M, R M → ∃ b₄, HasCoresolutions t (fun P => factorsFiniteSums.{w} B P ∧
    ∀ N, t.le (-1) N → ∀ f : P ⟶ N, f = 0) b₄ M)

include G hG hdetect adj adj' hff hr hle hge hI hsupp hloc hQN hQ hQ' hp hdim hcap he hc hR hR' hcK
  hres hres' in
/-- **Values of compact objects from bounds on charts and frames.** -/
theorem exists_retract_of_frames {M : B} (hM : R M) :
    ∃ K, factorsFiniteSums.{w} C K ∧ Nonempty (Retract M (c.obj K)) := by
  let _ := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have : e.IsTriangulated := adj.isTriangulated_leftAdjoint
  let _ := adj'.rightAdjointCommShift ℤ
  have := adj'.commShift_of_leftAdjoint ℤ
  have : d.IsTriangulated := adj'.isTriangulated_rightAdjoint
  have := adj'.leftAdjoint_preservesColimits
  have : IsIso adj'.counit := (Adjunction.Triple.mk adj adj').isIso_unit_iff_isIso_counit.1 ‹_›
  have hVe (P : B) (hP : factorsFiniteSums.{w} B P) : factorsFiniteSums.{w} C (e.obj P) :=
    factorsFiniteSums_obj adj hP
  have hVed (P : B) (hP : factorsFiniteSums.{w} B P) : Nonempty (e.obj P ≅ d.obj P) :=
    adj.nonempty_iso_of_bijective_map adj' (hff _ (hVe P hP))
  obtain ⟨N, ⟨i⟩, hN⟩ := hQN (d.obj M)
  let j : c.obj N ≅ M⟦b₀⟧ := c.mapIso i ≪≫ (c.commShiftIso b₀).app (d.obj M) ≪≫
    (shiftFunctor B b₀).mapIso (asIso (adj'.counit.app M))
  have hN' : Relation.ReflTransGen IsEndFibre (c.obj N) (c.obj (Q.obj (d.obj M))) :=
    hN.lift c.obj fun _ _ h => h.map c
  have hRN : R (c.obj N) := R.prop_of_iso j.symm (R.le_shift b₀ _ hM)
  have hRQ : R (c.obj (Q.obj (d.obj M))) := by
    generalize c.obj (Q.obj (d.obj M)) = Y at hN'
    induction hN' with
    | refl => exact hRN
    | tail _ h ih =>
      obtain ⟨m, φ, f, h, -, hT⟩ := h
      exact R.ext_of_isTriangulatedClosed₁ _ hT ih (R.le_shift m _ ih)
  obtain ⟨n₁, n₂, h₁, h₂⟩ := hR' _ hRQ
  obtain ⟨b₄, hb₄⟩ := hres' M hM
  refine exists_retract_of_thick (fun F G hF _ => (hff F hF G).2)
    (exists_retract_of_charts G hG hdetect adj adj' hr hle hge hI hsupp hloc Q hQ hQ' p hp hdim hcap
      he hc (fun K hK => (hR' _ (hcK K hK)).elim fun _ h => h.imp fun _ h => h.2)
      (fun P hP => hP.2) (fun P hP => hVe P hP.1) hres (fun P hP => hP.2) (fun P hP => ?_)
      (fun P hP => hVed P hP.1) hb₄ (R.le_shift (-1) _ hRQ) h₁ h₂)
    fun Φ _ _ hΦ => (Φ.prop_shift_iff_of_isStableUnderShift M b₀).1
      (Φ.prop_of_iso j (prop_of_isEndFibre hR hRN hN' Φ hΦ))
  obtain ⟨a⟩ := hVed P hP.1
  exact (factorsFiniteSums.{w} C).prop_of_iso a (hVe P hP.1)

end Triangulated

end CategoryTheory
