/-
Tests for the values of `Z̃^Y` in homology colours.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YValueImage
import Canon.FiniteTypeFoundations.CylinderLie.Homology.Sanity
import Canon.FiniteTypeFoundations.CylinderLie.Transport.Sanity
import Canon.Lemmas.FurtherTheory.CylinderValues.TransportBijective
import Canon.Lemmas.FurtherTheory.CylinderValues.Tripod
import Canon.Lemmas.FurtherTheory.CylinderValues.TripodImage
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.InternalDegree
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PartsValues
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Weight
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tests for `IsYValueImage`

* In every genus the empty diagram alone is the image of a cylinder, over the disc of the product;
  over `F_3` a value with the tripod on `1⁺, 2⁺, 3⁺` has an image with minus the tripod on the
  parallels, which is not zero.
* The form: the intersection form, which is the source's, gives exactly one map.  Any other form
  gives the same images up to a bijection of the series, the same for all cylinders and associators.
* The image determines the value of `Z̃^Y`, whatever the form.  In tripods a leg `i⁻` goes to one on
  the meridian and a leg `i⁺` to one on the parallel.
* The images are those of exponentials of connected diagrams with vertices: each begins with the
  empty diagram, so zero is none, and `1 + T` has an image of no cylinder for a tripod `T`.
* Only a group-like associator gives images.
* The monoid homomorphism: for the functor which the values of the LMO invariant form, every
  homology cylinder has one image, that of the product is the empty diagram, and stacking goes to
  the star product of the intersection form.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie.YValueImageSanity

open Jacobi SymplecticJacobi

variable {g : ℕ} {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}

/-- **The image determines the value**, whatever the form: a series without struts is a value of
`Z̃^Y` exactly if its image is one of the cylinder. -/
theorem isYValueImage_homologyColours_iff
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) (x : Cylinder g)
    {u : JacobiSeries ℚ (Fin g ⊕ Fin g)} (hu : JacobiSeries.yPart ℚ _ u = u) :
    IsYValueImage (homologyColours ω) Φ x (homologyColours ω u) ↔ IsYValue Φ x u := by
  refine ⟨fun ⟨v, hv, h⟩ => ?_, fun h => ⟨u, h, rfl⟩⟩
  rwa [(FurtherTheory.CylinderValues.bijOn_chiInverseSPhi ω).injOn hu
    (TransportSanity.yPart_of_isYValue hv) h]

/-- **The source's map**: the intersection form gives exactly one map `χ⁻¹ ∘ s ∘ φ`. -/
theorem existsUnique_homologyColours (g : ℕ) :
    ∃! F : JacobiSeries ℚ (Fin g ⊕ Fin g) → SymplecticJacobi.Series (RationalHomology g),
      ∃ ω, IsIntersectionForm ω ∧ F = homologyColours ω :=
  ⟨_, ⟨standardForm g, isIntersectionForm_standardForm g, rfl⟩, fun _ ⟨_, hω, hF⟩ =>
    hF.trans (homologyColours_congr
      (Sanity.eq_of_isIntersectionForm (isIntersectionForm_standardForm g) hω))⟩

/-- **The choice of the form is harmless**: another form gives the same images up to a bijection of
the series, which depends neither on the cylinder nor on the associator. -/
theorem exists_equiv_isYValueImage
    (ω ω' : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) :
    ∃ T : SymplecticJacobi.Series (RationalHomology g) ≃
        SymplecticJacobi.Series (RationalHomology g),
      ∀ (Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)) (x : Cylinder g) s,
        IsYValueImage (homologyColours ω) Φ x s ↔
          IsYValueImage (homologyColours ω') Φ x (T s) := by
  let e (η : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) :=
    ((FurtherTheory.CylinderValues.bijOn_chiInverseSPhi η).equiv _).trans (Equiv.Set.univ _)
  refine ⟨(e ω).symm.trans (e ω'), fun Φ x s => ?_⟩
  have hs : homologyColours ω ((e ω).symm s).1 = s := (e ω).apply_symm_apply s
  have h := (isYValueImage_homologyColours_iff (Φ := Φ) ω x ((e ω).symm s).2).trans
    (isYValueImage_homologyColours_iff ω' x ((e ω).symm s).2).symm
  rwa [hs] at h

/-- **Every image begins with the empty diagram**, with coefficient one. -/
theorem component_zero_of_isYValueImage
    (h0 : GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ} {x : Cylinder g}
    {s : SymplecticJacobi.Series (RationalHomology g)}
    (h : IsYValueImage (homologyColours ω) Φ x s) :
    s.component 0 = SymplecticJacobi.Space.emptyDiagram (RationalHomology g) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact TransportSanity.component_zero_transport h0 ω hu

/-- **Non-example**: the zero series is an image of no cylinder. -/
theorem not_isYValueImage_zero
    (h0 : GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) (x : Cylinder g) :
    ¬ IsYValueImage (homologyColours ω) Φ x 0 := by
  intro h
  have e := congrArg (so3Weight fun _ : Fin 3 => (0 : RationalHomology g →ₗ[ℚ] ℚ))
    (component_zero_of_isYValueImage h0 h)
  rw [show SymplecticJacobi.Series.component (0 : SymplecticJacobi.Series (RationalHomology g)) 0 =
      (0 : SymplecticJacobi.Space (RationalHomology g)) from rfl, map_zero,
    SymplecticJacobi.Space.emptyDiagram, show (Fin.elim0 : Fin 0 → RationalHomology g) =
      fun l => l.elim0 from funext fun l => l.elim0, so3Weight_ofFin _ _ fun l => l.elim0] at e
  simp [colourProduct, Diagram.stateSum, Diagram.vertexProd, Diagram.IsColoring] at e

/-- **Every image, in every genus, comes from the exponential of connected diagrams with
vertices**, as the source's series are group-like without struts. -/
theorem exists_exp_of_isYValueImage
    (hA : StrandChord.IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ)
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ} {x : Cylinder g}
    {s : SymplecticJacobi.Series (RationalHomology g)}
    (h : IsYValueImage (homologyColours ω) Φ x s) :
    ∃ y, JacobiSeries.connectedPart ℚ _ y = y ∧
      y ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) 1 ∧
      s = homologyColours ω (GradedCompletion.exp y) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨y, hy, hy1, rfl⟩ := TransportSanity.exists_exp_of_isYValue hA hG hu
  exact ⟨y, hy, hy1, rfl⟩

/-- The map `χ⁻¹ ∘ s ∘ φ` carries the empty diagram to the empty diagram alone. -/
theorem component_homologyColours_one (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
    {j : ℕ} (hj : j ≠ 0) :
    (homologyColours ω (1 : JacobiSeries ℚ (Fin g ⊕ Fin g))).component j = 0 := by
  simp only [SymplecticJacobi.Series.component, homologyColours,
    SymplecticJacobi.Series.chiInverseSPhi]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, GradedCompletion.component_one]
  split_ifs
  · rw [DiagramSpace.one_def, DiagramSpace.keep_of, if_neg (by simpa using Ne.symm hj), map_zero]
  · simp only [map_zero]

/-- **Real example in every genus**: a homology cylinder whose image is the empty diagram alone,
whatever the form and the associator. -/
theorem exists_isYValueImage (hA : StrandChord.IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ)
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) :
    ∃ (x : Cylinder g) (s : SymplecticJacobi.Series (RationalHomology g)),
      IsYValueImage (homologyColours ω) Φ x s ∧
      s.component 0 = SymplecticJacobi.Space.emptyDiagram (RationalHomology g) ∧
      ∀ j, j ≠ 0 → s.component j = 0 := by
  obtain ⟨x, hx⟩ := TransportSanity.exists_isYValue_one hA hG g
  exact ⟨x, _, ⟨1, hx, rfl⟩, TransportSanity.component_zero_transport hG.component_zero ω hx,
    fun _ => component_homologyColours_one ω⟩

/-- **Real example**: over the disc this is the product. -/
theorem exists_isYValueImage_product_disc (hA : StrandChord.IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ)
    (ω : RationalHomology 0 →ₗ[ℚ] RationalHomology 0 →ₗ[ℚ] ℚ) :
    ∃ s, IsYValueImage (homologyColours ω) Φ (1 : Cylinder 0) s ∧
      s.component 0 = SymplecticJacobi.Space.emptyDiagram (RationalHomology 0) ∧
      ∀ j, j ≠ 0 → s.component j = 0 := by
  obtain ⟨hu, -⟩ := TransportSanity.isYValue_product_disc hA hG
  rw [FurtherTheory.CylinderValues.yPart_id] at hu
  exact ⟨_, ⟨1, hu, rfl⟩, TransportSanity.component_zero_transport hG.component_zero ω hu,
    fun _ => component_homologyColours_one ω⟩

/-- **The rule for the colours**: a series without struts, whose part with one vertex is a tripod
without legs `i⁻` and `i⁺`, is a value of a cylinder exactly if its image is one of the cylinder.
The image has minus the tripod in which `α_i` stands for `i⁻` and `β_i` for `i⁺`. -/
theorem isYValueImage_iff_of_tripod {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (hω : IsIntersectionForm ω) (x : Cylinder g) {u : JacobiSeries ℚ (Fin g ⊕ Fin g)}
    (hu : JacobiSeries.yPart ℚ _ u = u) {col : Fin 3 → Fin g ⊕ Fin g}
    (hcol : ∀ a b i, col a = Sum.inr i → col b ≠ Sum.inl i)
    (h : ∀ d, GradedCompletion.component _ d (JacobiSeries.iDegreePart ℚ _ 1 u) =
      if d = 2 then DiagramSpace.of ℚ tripod col else 0) :
    (IsYValueImage (homologyColours ω) Φ x (homologyColours ω u) ↔ IsYValue Φ x u) ∧
      (homologyColours ω u).component 1 = -SymplecticJacobi.Space.ofFin tripod fun l =>
        Sum.elim rationalParallel rationalMeridian (col l) :=
  ⟨isYValueImage_homologyColours_iff ω x hu, FurtherTheory.CylinderValues.component_one_of_tripod
    ω _ _ (fun a b i j ha hb => (hω.2 i j).2.2.trans
      (if_neg fun hij => hcol a b i ha (hb.trans (congrArg _ hij.symm)))) h⟩

/-- **Real example with a tripod**: over `F_3` a homology cylinder has a value `u` whose part with
one vertex is the tripod on `1⁺, 2⁺, 3⁺`.  The image of `u` begins with the empty diagram and minus
the tripod on `β₁, β₂, β₃`, which is not zero. -/
theorem exists_isYValueImage_tripod (hA : StrandChord.IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ)
    (ω : RationalHomology 3 →ₗ[ℚ] RationalHomology 3 →ₗ[ℚ] ℚ) :
    ∃ (x : Cylinder 3) (u : JacobiSeries ℚ (Fin 3 ⊕ Fin 3)),
      (∀ d, GradedCompletion.component _ d (JacobiSeries.iDegreePart ℚ _ 1 u) =
        if d = 2 then DiagramSpace.of ℚ tripod Sum.inl else 0) ∧
      IsYValueImage (homologyColours ω) Φ x (homologyColours ω u) ∧
      (homologyColours ω u).component 0 =
        SymplecticJacobi.Space.emptyDiagram (RationalHomology 3) ∧
      (homologyColours ω u).component 1 = -SymplecticJacobi.Space.ofFin tripod rationalParallel ∧
      (homologyColours ω u).component 1 ≠ 0 := by
  obtain ⟨x, z, hz, h1⟩ := FurtherTheory.CylinderValues.exists_isLMOValue_tripod hA hG
  have hu (d : ℕ) : GradedCompletion.component _ d (JacobiSeries.iDegreePart ℚ _ 1
      (JacobiSeries.yPart ℚ _ z.1)) = if d = 2 then DiagramSpace.of ℚ tripod Sum.inl else 0 := by
    rw [h1, FurtherTheory.YTripod.tripodSeries, GradedCompletion.component_ofHomogeneous]
    exact congrArg (if d = 2 then · else 0)
      (congrArg (DiagramSpace.of ℚ · Sum.inl) (Diagram.ext (by decide)))
  have h := FurtherTheory.CylinderValues.component_one_of_tripod ω rationalMeridian
    rationalParallel (fun _ _ _ _ h => absurd h Sum.inl_ne_inr) hu
  refine ⟨x, _, hu, ⟨_, ⟨z, hz, rfl⟩, rfl⟩,
    TransportSanity.component_zero_transport hG.component_zero ω ⟨z, hz, rfl⟩, h, h ▸ fun h0 => ?_⟩
  have e := TransportProbe.so3Weight_dual (fun i => standardForm 3 (rationalMeridian i))
    rationalParallel fun i j => ((isIntersectionForm_standardForm 3).2 i j).2.2
  rw [show SymplecticJacobi.Space.ofFin tripod rationalParallel = 0 from neg_eq_zero.1 h0,
    map_zero] at e
  exact zero_ne_one e

/-- **Non-example**: in genus three `1 + T`, for the tripod `T` on `1⁺, 2⁺, 3⁺`, has no struts and
begins with the empty diagram, but is no exponential of connected diagrams.  So it goes to an image
of no cylinder. -/
theorem not_isYValueImage_one_add_tripod (hA : StrandChord.IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ)
    (ω : RationalHomology 3 →ₗ[ℚ] RationalHomology 3 →ₗ[ℚ] ℚ) (x : Cylinder 3)
    {u : JacobiSeries ℚ (Fin 3 ⊕ Fin 3)} (hu : ∀ d, GradedCompletion.component _ d u =
      (if d = 0 then 1 else 0) + if d = 2 then DiagramSpace.of ℚ tripod Sum.inl else 0) :
    ¬ IsYValueImage (homologyColours ω) Φ x (homologyColours ω u) := by
  classical
  intro h
  let T : DiagramSpace ℚ (Fin 3 ⊕ Fin 3) := DiagramSpace.of ℚ tripod Sum.inl
  have hY : JacobiSeries.yPart ℚ _ u = u := by
    have h1 : DiagramSpace.keepY (Fin 3 ⊕ Fin 3) 1 = 1 := by
      rw [DiagramSpace.one_def, DiagramSpace.keep_of,
        if_pos (show DiagramSpace.IsSubstantial Set.univ _ _ from fun l => l.elim0)]
    have hT : DiagramSpace.keepY _ T = T := (DiagramSpace.keep_of _ _ _).trans
      (if_pos ((DiagramSpace.isSubstantial_univ_iff _ _).2 tripod_legsOnVertices))
    refine GradedCompletion.ext fun d => ?_
    rw [JacobiSeries.yPart, GradedCompletion.component_mapL, hu, map_add]
    refine congrArg₂ (· + ·) ?_ ?_ <;> split_ifs <;> first | exact map_zero _ | assumption
  obtain ⟨y, hy, hy1, e⟩ :=
    TransportSanity.exists_exp_of_isYValue hA hG ((isYValueImage_homologyColours_iff ω x hY).1 h)
  let c := fun d => GradedCompletion.component (DiagramSpace.degreePart ℚ (Fin 3 ⊕ Fin 3)) d y
  have h0 : c 0 = 0 := by
    show GradedCompletion.component _ 0 y = 0
    rw [← JacobiSeries.mem_iFilter_iff.mp hy1 0, DiagramSpace.keepGe_eq_zero (by omega)
      (GradedCompletion.component_mem 0 y)]
  have hd : ∀ d, ∑ n ∈ Finset.range (d + 1),
      ((n.factorial : ℚ)⁻¹) • GradedCompletion.component _ d (y ^ n) =
        (if d = 0 then 1 else 0) + if d = 2 then T else 0 := fun d => by
    rw [← hu, e]
    exact (GradedCompletion.component_exp y d).symm
  have h1 : c 1 = 0 := by
    simpa [Finset.sum_range_succ, c, GradedCompletion.component_one] using hd 1
  -- a power of a series from degree `2` on begins in twice the degree
  have hy2 : y ∈ GradedCompletion.degreeGE _ 2 := GradedCompletion.mem_degreeGE.2 fun d hd => by
    interval_cases d
    exacts [h0, h1]
  have hpow : ∀ n, y ^ n ∈ GradedCompletion.degreeGE _ (2 * n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact pow_succ y n ▸ GradedCompletion.mul_mem_degreeGE ih hy2
  have hlow : ∀ {d n : ℕ}, d < 2 * n → GradedCompletion.component _ d (y ^ n) = 0 :=
    fun {d n} hdn => GradedCompletion.mem_degreeGE.1 (hpow n) d hdn
  have h2 : c 2 = T := by
    have e2 := hd 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      GradedCompletion.component_one, hlow (show 2 < 2 * 2 by norm_num)] at e2
    simpa [c] using e2
  have hsq : GradedCompletion.component _ 4 (y ^ 2) = c 2 * c 2 := by
    rw [sq, GradedCompletion.component_mul, Finset.sum_eq_single (2, 2)]
    · rintro ⟨a, b⟩ hp hne
      have hab : a + b = 4 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rcases show a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1 by
        by_contra hn
        push Not at hn
        exact hne (Prod.ext (by omega) (by omega)) with rfl | rfl | rfl | rfl
      all_goals simp only [show GradedCompletion.component _ 0 y = 0 from h0,
        show GradedCompletion.component _ 1 y = 0 from h1, zero_mul, mul_zero]
    · simp
  have h4 : c 4 + (2 : ℚ)⁻¹ • (T * T) = 0 := by
    have e4 := hd 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      GradedCompletion.component_one, hlow (show 4 < 2 * 3 by norm_num),
      hlow (show 4 < 2 * 4 by norm_num), hsq, h2] at e4
    simpa [c, Nat.factorial] using e4
  let P := DiagramSpace.keep ℚ (DiagramSpace.connected_stable (C := Fin 3 ⊕ Fin 3))
  have hc : P (c 4) = c 4 := by
    have := congrArg (GradedCompletion.component _ 4) hy
    rwa [JacobiSeries.connectedPart, GradedCompletion.component_mapL] at this
  have hTT : P (T * T) = 0 := (congrArg P (DiagramSpace.of_mul_of _ _ _ _)).trans
    ((DiagramSpace.keep_of _ _ _).trans
      (if_neg (DiagramSpace.not_connected_sum_of_legs _ _ (0 : Fin 3) (0 : Fin 3))))
  have hc4 : c 4 = 0 := by
    simpa [hc, hTT] using congrArg P h4
  have hT : T * T = 0 := by simpa [hc4] using h4
  have ev := congrArg (DiagramSpace.crossEval ℚ fun (z : Fin 3 ⊕ Fin 3) a =>
    if Sum.elim id id z = a then (1 : ℚ) else 0) hT
  rw [DiagramSpace.crossEval_mul, map_zero, mul_self_eq_zero,
    show T = DiagramSpace.of ℚ Diagram.tripod Sum.inl from
      congrArg (DiagramSpace.of ℚ · _) (Diagram.ext (by decide)),
    DiagramSpace.crossEval_tripod, Finset.sum_eq_single ![0, 1, 2]] at ev
  · simp [Fin.prod_univ_three, epsilon, epsilonInt_zero_one_two] at ev
  · intro a _ ha
    obtain ⟨l, hl⟩ := Function.ne_iff.1 ha
    rw [mul_eq_zero]
    refine Or.inl (Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun h => hl ?_))
    fin_cases l <;> simpa using h.symm
  · simp

/-- **Only a group-like associator gives images**: the constant series `2` gives none. -/
theorem not_isYValueImage_two (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
    (x : Cylinder g) (s : SymplecticJacobi.Series (RationalHomology g)) :
    ¬ IsYValueImage (homologyColours ω) (algebraMap ℚ _ 2) x s :=
  fun ⟨u, hu, _⟩ => TransportSanity.not_isYValue_two x u hu

section Functor

open CategoryTheory

variable (F : LCobQ ⥤ TsACat ℚ)
  (hF : ∀ w : LCobQ, F.obj w = NonAssocWord.length (w : NonAssocWord Unit))
  (hval : ∀ (w v : LCobQ) (M : w ⟶ v)
    (z : topSubstantial ℚ (NonAssocWord.length (w : NonAssocWord Unit))
      (NonAssocWord.length (v : NonAssocWord Unit))),
    IsLMOValue Φ (w : NonAssocWord Unit) (v : NonAssocWord Unit) (Subtype.val M) z ↔
      F.map M = eqToHom (hF w) ≫ z ≫ eqToHom (hF v).symm)
include hval

/-- **Every cylinder has exactly one image** for the functor which the values of the LMO invariant
form. -/
theorem existsUnique_isYValueImage (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
    (x : Cylinder g) : ∃! s, IsYValueImage (homologyColours ω) Φ x s := by
  obtain ⟨u, hu, h⟩ := TransportSanity.existsUnique_isYValue F hF hval x
  exact ⟨_, ⟨u, hu, rfl⟩, fun s ⟨v, hv, hs⟩ => by rw [hs, h v hv]⟩

/-- **The product goes to the empty diagram** alone. -/
theorem component_of_isYValueImage_one (hG : StrandChord.IsGroupLike Φ)
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    {s : SymplecticJacobi.Series (RationalHomology g)}
    (h : IsYValueImage (homologyColours ω) Φ 1 s) (j : ℕ) :
    s.component j =
      if j = 0 then SymplecticJacobi.Space.emptyDiagram (RationalHomology g) else 0 := by
  have h1 := TransportSanity.isYValue_one F hF hval (g := g)
  obtain ⟨u, hu, rfl⟩ := h
  rw [(TransportSanity.existsUnique_isYValue F hF hval 1).unique hu h1]
  split_ifs with hj
  · subst hj
    exact TransportSanity.component_zero_transport hG.component_zero ω h1
  · exact component_homologyColours_one ω hj

/-- **Stacking goes to the star product** of the intersection form. -/
theorem component_of_isYValueImage_mul (hA : StrandChord.IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ)
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ} (hω : IsIntersectionForm ω)
    {x y : Cylinder g} {s t r : SymplecticJacobi.Series (RationalHomology g)}
    (hs : IsYValueImage (homologyColours ω) Φ x s)
    (ht : IsYValueImage (homologyColours ω) Φ y t)
    (hr : IsYValueImage (homologyColours ω) Φ (x * y) r)
    (k : ℕ) : r.component k = ∑ i ∈ Finset.range (k + 1),
      SymplecticJacobi.Space.star ω (s.component i) (t.component (k - i)) := by
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hs
  obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := ht
  have hab : IsYValue Φ (x * y) (JacobiSeries.yPart ℚ _ (TsA.comp a b).1) :=
    ⟨_, FurtherTheory.CylinderValues.isLMOValue_mul_of_functor F hF hval ha hb, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hr
  rw [(TransportSanity.existsUnique_isYValue F hF hval (x * y)).unique hw hab]
  simp only [homologyColours, SymplecticJacobi.Series.chiInverseSPhi_yPart]
  refine SymplecticJacobi.Series.component_chiInverseSPhi_comp ω _ _ hω.1
    (fun i j => (hω.2 i j).1) (fun i j => (hω.2 i j).2.1) (fun i j => (hω.2 i j).2.2) k a b ?_ ?_
  · obtain ⟨M, hM, hcyl⟩ := x.2
    rw [← hM] at ha
    exact (eq_id_mul_yPart_of_isLMOValue hA hG (readsLinking hA hG) hcyl.2.2 ha).1
  · obtain ⟨M, hM, hcyl⟩ := y.2
    rw [← hM] at hb
    exact (eq_id_mul_yPart_of_isLMOValue hA hG (readsLinking hA hG) hcyl.2.2 hb).1

end Functor

end FiniteTypeFoundations.CylinderLie.YValueImageSanity

end
