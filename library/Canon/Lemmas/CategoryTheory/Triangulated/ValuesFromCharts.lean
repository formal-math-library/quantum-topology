import Canon.Lemmas.CategoryTheory.Triangulated.CompactValues
import Canon.Lemmas.CategoryTheory.Triangulated.DualsOnParts

/-!
# Values of compact objects from bounds on charts

Let `e ⊣ c ⊣ d` be exact functors between triangulated categories with t-structures, and let exact
functors `r w`, the charts, have right adjoints.  Bounds for `e` and `c`, for the direct images of
injective objects from charts and for an endofunctor `Q` show that `c (Q (d M))` is a summand of the
value of `c` at a compact object, if `M` has resolutions on both sides.

## Main results

* `CategoryTheory.Triangulated.exists_retract_of_charts`
-/

universe w v v' u u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C] {ι : Type w} (G : ι → C)
  (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] [IsTriangulated B]
  {e : B ⥤ C} [e.CommShift ℤ] [e.IsTriangulated] {c : C ⥤ B} [c.CommShift ℤ] [c.IsTriangulated]
  {d : B ⥤ C} [d.CommShift ℤ] [d.IsTriangulated] (adj : e ⊣ c) (adj' : c ⊣ d)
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
  (Q : C ⥤ C) [Q.CommShift ℤ] [Q.IsTriangulated] {b₂ b₃ : ℤ}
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
  (hcK : ∀ K, factorsFiniteSums.{w} C K → ∃ n, t.ge n (c.obj K))
  -- resolutions
  {V V' R : ObjectProperty B} (hV : V ≤ t.le 0)
  (hVe : ∀ P, V P → factorsFiniteSums.{w} C (e.obj P)) (hres : HasResolutions t V R)
  (hV' : ∀ P, V' P → ∀ M, t.le (-1) M → ∀ f : P ⟶ M, f = 0)
  (hVd : ∀ P, V' P → factorsFiniteSums.{w} C (d.obj P))
  (hVed : ∀ P, V' P → Nonempty (e.obj P ≅ d.obj P))

include G hG hdetect adj adj' hr hle hge hI hsupp hloc hQ hQ' hp hdim hcap he hc hcK hV hVe hres hV'
  hVd hVed in
/-- **Values of compact objects from bounds on charts.** -/
theorem exists_retract_of_charts {M : B} {b₀ : ℤ} (hM : HasCoresolutions t V' b₀ M)
    (hM' : R ((c.obj (Q.obj (d.obj M)))⟦(-1 : ℤ)⟧)) {n₁ n₂ : ℤ}
    (h₁ : t.le n₁ (c.obj (Q.obj (d.obj M)))) (h₂ : t.ge n₂ (c.obj (Q.obj (d.obj M)))) :
    ∃ K, factorsFiniteSums.{w} C K ∧ Nonempty (Retract (c.obj (Q.obj (d.obj M))) (c.obj K)) := by
  have hdual (i : L) {Y : C} {m : ℤ} (hY : ∀ F, (jointKernel r (p i)).rightOrthogonal F → s.le 0 F →
      ∀ j ≥ m, ∀ u : (toPart r (p i)).obj Y ⟶ (toPart r (p i)).obj (F⟦j⟧), u = 0) {E : C}
      (hE : ∃ P, V P ∧ Nonempty (e.obj P ≅ E)) {T : C} {ε : (E ⟶ T) →+ AddCircle (1 : ℚ)}
      (hT : IsCharacterDual ε) {j : ℤ} (hj : m + b₅ + b ≤ j)
      (u : (toPart r (p i)).obj Y ⟶ (toPart r (p i)).obj (T⟦j⟧)) : u = 0 := by
    obtain ⟨P, hP, ⟨a⟩⟩ := hE
    obtain ⟨⟨l, hl⟩, n, hn⟩ := hsupp E ((factorsFiniteSums.{w} C).prop_of_iso a (hVe P hP))
    exact eq_zero_of_isCharacterDual hr hle hge hI (p i) (hloc (p i)) hY
      ((s.le b).prop_of_iso a (he P (hV P hP))) hl hn hT hj u
  refine exists_retract_of_hasApproximations G hG hdetect adj (fun i => toPart r (p i)) hres hV hVe
    he hcK (fun E hE => ?_) hM' h₁ h₂ (hasApproximations_of_hasCoresolutions adj'
      (fun i => toPart r (p i)) Q hM hVd hc hQ hcap (fun i => ?_) (b₃ := b₁ + 1 + b₃ + b₅ + b)
        fun i E hE T ε hT P hP j hj => hdual i (fun F hF hF' k hk u => ?_) hE hT hj)
  · obtain ⟨⟨l, hl⟩, -⟩ := hsupp E hE
    obtain ⟨i, hi⟩ := hp l
    have h : (jointKernel r (p i)).leftOrthogonal E := fun Z f hZ => hl Z (hi Z hZ) f
    exact ⟨i, fun Z f hf => (h.map_bijective_of_isTriangulated (toPart r (p i)) Z).1
      (hf.trans (Functor.map_zero _ _ _).symm)⟩
  · obtain ⟨m, hm⟩ := hdim i
    exact ⟨m + b₅ + b, fun E hE T ε hT Z hZ j hj => hdual i (fun F _ hF => hm Z F hZ hF) hE hT hj⟩
  · obtain ⟨f, rfl⟩ := (ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated
      (ObjectProperty.le_shift _ k _ hF) (toPart r (p i)) (Q.obj (d.obj P))).2 u
    rw [hQ' (d.obj P) F (b₁ + 1) (fun j hj v => ?_) k hk f, Functor.map_zero]
    obtain ⟨a⟩ := hVed P hP
    rw [← cancel_epi a.hom, comp_zero]
    have h1 : t.le (-1) (c.obj (F⟦j⟧)) := (t.le _).prop_of_iso ((c.commShiftIso j).symm.app F)
      (t.le_monotone (by lia) _ (t.le_shift b₁ j (b₁ - j) (by ring) _ (hc F hF')))
    exact (adj.homEquiv _ _).injective ((hV' P hP _ h1 _).trans (hV' P hP _ h1 _).symm)

end CategoryTheory.Triangulated

