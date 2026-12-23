/-
Tests for the pushforward along the projection from a product.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectiveLine
import Canon.Lemmas.Algebra.Homology.AlternatingCech.ChangeOfOrder
import Canon.Lemmas.Algebra.Homology.AlternatingCech.HomologyClass

/-!
# Tests for the derived pushforward along a projection

Along an affine factor, covered by itself, the pushforward is the module of sections with the same
weights.  The projective line with its two torus-stable charts has in the pushforward to a point
the cohomology of `O(k)`: in degree zero the weights `0, …, k` and in degree one `k + 1, …, -1`,
each once, and nothing else.  The order of the charts does not matter.
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.PushforwardSanity

open CategoryTheory Limits ProjectiveLine TensorProduct

section Single

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- The restrictions of a module to the intersections of the charts. -/
abbrev chartSystem (M : (X.prod Y).Modules) : Finset ι ⥤ Y.Modules :=
  (sndSystem chartPos fun hS h => chartPos_mono hS h).obj M

/-- The pushforward of a module placed in degree zero. -/
abbrev pushCohomology (M : (X.prod Y).Modules) (n : ℤ) : Y.Modules :=
  (DerivedCategory.homologyFunctor Y.Modules n).obj
    ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M))

/-- Its cohomology is that of the ordered Čech complex. -/
theorem pushCohomology_iso (M : (X.prod Y).Modules) (q : ℕ) :
    Nonempty (pushCohomology M q ≅ (FinsetComplex.complex (chartSystem M)).homology q) :=
  ⟨(DerivedCategory.homologyFunctor Y.Modules (q : ℤ)).mapIso
      ((derivedPushforwardSnd X Y).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M) ≪≫
        (CochainComplex.descendFactors (pushforwardComplex X Y)).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors Y.Modules (q : ℤ)).app _ ≪≫
    (AlternatingCech.homology_totalOn_single_iso _ (Iso.refl M) (Int.natCast_nonneg q)).some ≪≫
    eqToIso (by simp)⟩

/-- In degree zero it vanishes at an open and weight when the differential is injective there. -/
theorem subsingleton_pushCohomology_zero (M : (X.prod Y).Modules) (A : Y.Site) :
    Subsingleton ((pushCohomology M 0).obj.obj A) ↔
      Function.Injective ((evalAt A).map (FinsetComplex.d (chartSystem M) 0)) := by
  obtain ⟨i⟩ := pushCohomology_iso M 0
  exact (Equiv.subsingleton_congr ((evalAt A).mapIso i).toLinearEquiv.toEquiv).trans
    (subsingleton_homology_zero _ A)

/-- In degree one, with two charts, it vanishes when the differential is surjective. -/
theorem subsingleton_pushCohomology_one (hι : Fintype.card ι = 2) (M : (X.prod Y).Modules)
    (A : Y.Site) :
    Subsingleton ((pushCohomology M 1).obj.obj A) ↔
      Function.Surjective ((evalAt A).map (FinsetComplex.d (chartSystem M) 0)) := by
  obtain ⟨i⟩ := pushCohomology_iso M 1
  exact (Equiv.subsingleton_congr ((evalAt A).mapIso i).toLinearEquiv.toEquiv).trans
    (subsingleton_homology_one _ A hι)

/-- A module has no cohomology in negative degrees. -/
theorem isZero_pushCohomology_of_neg (M : (X.prod Y).Modules) {n : ℤ} (hn : n < 0) :
    IsZero (pushCohomology M n) := by
  refine IsZero.of_iso ?_ (((DerivedCategory.homologyFunctor Y.Modules n).mapIso
      ((derivedPushforwardSnd X Y).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M) ≪≫
        (CochainComplex.descendFactors (pushforwardComplex X Y)).app _)) ≪≫
    (DerivedCategory.homologyFunctorFactors Y.Modules n).app _)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (AlternatingCech.isZero_totalOn_single _ M hn)

/-- Along an affine factor covered by itself the pushforward is the module of sections over it,
with the same weights. -/
theorem nonempty_equiv_pushCohomology_zero [Subsingleton ι] (M : (X.prod Y).Modules)
    (A : Y.Site) :
    Nonempty ((pushCohomology M 0).obj.obj A ≅ M.obj.obj
      (⟨(⟨Finset.univ, Finset.univ_nonempty⟩, A.pos), A.wt⟩ : (X.prod Y).Site)) := by
  obtain ⟨i⟩ := pushCohomology_iso M 0
  let K := FinsetComplex.complex (chartSystem M)
  let s₀ : FinsetComplex.Simplex ι 0 :=
    ⟨Finset.univ, by
      have := Fintype.card_le_one_iff_subsingleton.2 ‹Subsingleton ι›
      have := Fintype.card_pos (α := ι)
      rw [Finset.card_univ]
      omega⟩
  have hf : (K.sc' 0 0 1).f = 0 := K.shape _ _ (by simp)
  have hg : (K.sc' 0 0 1).g = 0 := by
    show K.d 0 1 = 0
    exact FinsetComplex.hom_ext _ fun s hs =>
      absurd s.card_le_univ (by
        have := Fintype.card_le_one_iff_subsingleton.2 ‹Subsingleton ι›
        omega)
  have hs : ∀ s : FinsetComplex.Simplex ι 0, s = s₀ := fun s => Subtype.ext
    (Finset.eq_univ_of_card _ (by
      have := Fintype.card_le_one_iff_subsingleton.2 ‹Subsingleton ι›
      have := s.1.card_le_univ
      have := s.2
      omega))
  let c : (evalAt A).obj (FinsetComplex.obj (chartSystem M) 0) →ₗ[ℂ]
      M.obj.obj (siteAt X Y (chartPos (Finset.univ : Finset ι)) A) :=
    LinearMap.proj (⟨Finset.univ_nonempty⟩ : PLift s₀.1.Nonempty) ∘ₗ
      ((evalAt A).map (Pi.π _ s₀)).hom
  have hc : Function.Bijective c := by
    refine ⟨fun y z h => ?_, fun x => ?_⟩
    · exact (bijective_components _ A).1 (funext fun s => by
        obtain rfl := hs s
        exact funext fun h' => h)
    · obtain ⟨y, hy⟩ := (bijective_components _ A).2 fun s =>
        Eq.rec (motive := fun t _ => (evalAt A).obj ((chartSystem M).obj t.1))
          (fun _ => x) (hs s).symm
      exact ⟨y, congrFun (congrFun hy s₀) _⟩
  exact ⟨(evalAt A).mapIso (i ≪≫
    ShortComplex.homologyMapIso (K.isoSc' 0 0 1 (by simp) (by simp)) ≪≫
    (ShortComplex.HomologyData.ofZeros _ hf hg).left.homologyIso) ≪≫
    (LinearEquiv.ofBijective c hc).toModuleIso ≪≫
    M.obj.mapIso (eqToIso (by rw [siteAt, chartPos_of_nonempty Finset.univ_nonempty]))⟩

end Single

/-! ### The projective line -/

/-- The functions on an intersection of charts of the line are spanned by monomials. -/
theorem projectiveLine_ring (S : {s : Finset (Fin 2) // s.Nonempty}) :
    projectiveLine.ring S = AddMonoidAlgebra ℂ (lineWeights S) :=
  rfl

/-- The exponents: non-negative on the chart `0`, non-positive on the chart `1`, any on both. -/
theorem mem_lineWeights_iff (S : {s : Finset (Fin 2) // s.Nonempty}) (n : ℤ) :
    n ∈ lineWeights S ↔ ((1 : Fin 2) ∉ S.1 → 0 ≤ n) ∧ ((0 : Fin 2) ∉ S.1 → n ≤ 0) :=
  Iff.rfl

/-- The monomial of exponent `n` has the weight `n`. -/
theorem monomial_mem_piece (S : {s : Finset (Fin 2) // s.Nonempty}) (n : lineWeights S) :
    (AddMonoidAlgebra.single n (1 : ℂ) : AddMonoidAlgebra ℂ (lineWeights S)) ∈
      projectiveLine.piece S n :=
  coneCoaction_single _ n 1

/-- The sections of `O(k)` of weight `j`: one line where `j` is allowed, nothing elsewhere. -/
theorem mem_lineSections_iff (k : ℤ) (A : (projectiveLine.prod point).Site) (r : ℂ) :
    r ∈ lineSections k A ↔
      (¬(((1 : Fin 2) ∉ A.pos.1.1 → 0 ≤ A.wt) ∧ ((0 : Fin 2) ∉ A.pos.1.1 → A.wt ≤ k)) → r = 0) :=
  Iff.rfl

/-- These are the sections of the module. -/
theorem lineBundle_obj (k : ℤ) (A : (projectiveLine.prod point).Site) :
    (lineBundle k).obj.obj A = ModuleCat.of ℂ (lineSections k A) :=
  rfl

/-- A function acts on them by its value at the point `1` of the open orbit. -/
theorem lineBundle_map (k : ℤ) {A B : (projectiveLine.prod point).Site} (f : A ⟶ B)
    (r : lineSections k A) :
    (show lineSections k B from (lineBundle k).obj.map f r).1 = r.1 * evalOne B.pos f.1 :=
  rfl

/-- That value is one for a monomial. -/
theorem evalOne_monomial (S : {s : Finset (Fin 2) // s.Nonempty}) (n : lineWeights S) :
    evalOne (S, PUnit.unit)
      ((AddMonoidAlgebra.single n (1 : ℂ) : AddMonoidAlgebra ℂ (lineWeights S)) ⊗ₜ[ℂ] (1 : ℂ)) =
        1 := by
  have h := Algebra.TensorProduct.lift_tmul ((Map.id projectiveLine).app S)
    ((toPoint projectiveLine).app S) (fun _ _ => Commute.all _ _)
    (AddMonoidAlgebra.single n (1 : ℂ) : AddMonoidAlgebra ℂ (lineWeights S)) (1 : ℂ)
  have h1 : (toPoint projectiveLine).app S (1 : ℂ) = 1 := map_one (Algebra.ofId ℂ _)
  rw [h1, mul_one] at h
  refine (congrArg (AddMonoidAlgebra.lift ℂ ℂ (lineWeights S) 1) h).trans ?_
  exact (AddMonoidAlgebra.lift_single (R := ℂ) (A := ℂ) 1 n 1).trans (by simp)

/-- The weights of the sections of `O(k)` on the two charts. -/
theorem hasSection_chartPos_iff (k j : ℤ) (i : Fin 2) :
    HasSection k ⟨(chartPos {i}, PUnit.unit), j⟩ ↔
      (i = 0 → 0 ≤ j) ∧ (i = 1 → j ≤ k) := by
  rw [chartPos_of_nonempty (Finset.singleton_nonempty i)]
  exact hasSection_chart_iff k j i

/-- The scalar on a chart of a zero cochain in the Čech complex of `O(k)`. -/
abbrev chartsValue {k j : ℤ} (y : (evalAt (⟨PUnit.unit, j⟩ : point.Site)).obj
    (FinsetComplex.obj (chartSystem (lineBundle k)) 0)) (i : Fin 2) : ℂ :=
  chartValue (pos := chartPos) (hpos := fun hS h => chartPos_mono hS h) y i

/-- A scalar on a chart without sections of the weight is zero. -/
theorem chartValue_eq_zero_of {k j : ℤ}
    (y : (evalAt (⟨PUnit.unit, j⟩ : point.Site)).obj
      (FinsetComplex.obj (chartSystem (lineBundle k)) 0)) (i : Fin 2)
    (h : (i = 0 ∧ j < 0) ∨ (i = 1 ∧ k < j)) :
    chartsValue y i = 0 :=
  chartValue_eq_zero y i fun h' => by
    obtain ⟨h0, h1⟩ := (hasSection_chartPos_iff k j i).1 h'
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have := h0 hi; omega
    · have := h1 hi; omega

/-- `H^1(P^1, O(k))` has the weights `k + 1, …, -1`. -/
theorem nontrivial_pushforward_one_iff (k j : ℤ) :
    Nontrivial ((pushCohomology (lineBundle k) 1).obj.obj (⟨PUnit.unit, j⟩ : point.Site)) ↔
      k < j ∧ j < 0 := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_pushCohomology_one (Fintype.card_fin 2)]
  constructor
  · intro h
    by_contra hj
    refine h fun x => ?_
    obtain ⟨r, hr⟩ : ∃ r, r = sectionValue Finset.univ_nonempty
        ((evalAt (⟨PUnit.unit, j⟩ : point.Site)).map
          (FinsetComplex.proj (lineSystem k chartPos fun hS h => chartPos_mono hS h) 1
            Finset.univ) x) := ⟨_, rfl⟩
    by_cases h0 : 0 ≤ j
    · obtain ⟨y, hy, -⟩ := exists_chartValue (k := k) (j := j) (pos := chartPos)
        (hpos := fun hS h => chartPos_mono hS h) ![-r, 0] (by
        intro i hi
        fin_cases i
        · exact absurd ((hasSection_chartPos_iff k j 0).2 ⟨fun _ => h0, by simp⟩) hi
        · rfl)
      exact ⟨y, eq_of_sectionValue (by rw [sectionValue_d, hy, hy, ← hr]; simp)⟩
    · obtain ⟨y, hy, -⟩ := exists_chartValue (k := k) (j := j) (pos := chartPos)
        (hpos := fun hS h => chartPos_mono hS h) ![0, r] (by
        intro i hi
        fin_cases i
        · rfl
        · exact absurd ((hasSection_chartPos_iff k j 1).2 ⟨by simp, fun _ => by omega⟩) hi)
      exact ⟨y, eq_of_sectionValue (by rw [sectionValue_d, hy, hy, ← hr]; simp)⟩
  · rintro ⟨hk, h0⟩ hsurj
    obtain ⟨x, hx⟩ := (bijective_components
      (fun s : FinsetComplex.Simplex (Fin 2) 1 =>
        (lineSystem k chartPos fun hS h => chartPos_mono hS h).obj s.1)
      (⟨PUnit.unit, j⟩ : point.Site)).2
      fun s => fun (hS : PLift s.1.Nonempty) => (⟨1, fun h => absurd (by
        rw [show chartPos s.1 = ⟨Finset.univ, Finset.univ_nonempty⟩ from
          (chartPos_of_nonempty hS.down).trans
            (Subtype.ext (Finset.eq_univ_of_card s.1 (by simp [s.2])))]
        exact hasSection_overlap k j) h⟩ : lineSections k ⟨(chartPos s.1, PUnit.unit), j⟩)
    obtain ⟨y, rfl⟩ := hsurj x
    have h1 := congrFun hx ⟨Finset.univ, rfl⟩
    have := sectionValue_d (pos := chartPos) (hpos := fun hS h => chartPos_mono hS h) y
    rw [FinsetComplex.proj, dif_pos (show (Finset.univ : Finset (Fin 2)).card = 2 from rfl)] at this
    refine one_ne_zero (α := ℂ) ((congrArg (sectionValue Finset.univ_nonempty) h1).symm.trans
      (this.trans (sub_eq_zero.2 ?_)))
    exact (chartValue_eq_zero_of y 1 (Or.inr ⟨rfl, hk⟩)).trans
      (chartValue_eq_zero_of y 0 (Or.inl ⟨rfl, h0⟩)).symm

/-- `H^0(P^1, O(k))` has the weights `0, …, k`. -/
theorem nontrivial_pushforward_zero_iff (k j : ℤ) :
    Nontrivial ((pushCohomology (lineBundle k) 0).obj.obj (⟨PUnit.unit, j⟩ : point.Site)) ↔
      0 ≤ j ∧ j ≤ k := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_pushCohomology_zero]
  constructor
  · intro h
    by_contra hj
    refine h fun y z hyz => ?_
    have hd := congrArg (fun x => sectionValue Finset.univ_nonempty
        ((evalAt (⟨PUnit.unit, j⟩ : point.Site)).map
          (FinsetComplex.proj (lineSystem k chartPos fun hS h => chartPos_mono hS h) 1
            Finset.univ) x)) hyz
    simp only [sectionValue_d] at hd
    obtain ⟨w, -, huniq⟩ := exists_chartValue (pos := chartPos)
      (hpos := fun hS h => chartPos_mono hS h) (chartsValue y)
      fun i hi => chartValue_eq_zero y i hi
    refine (huniq y fun _ => rfl).trans (huniq z ?_).symm
    have hz : chartsValue z 0 = chartsValue y 0 ∧ chartsValue z 1 = chartsValue y 1 := by
      change chartsValue y 1 - chartsValue y 0 = chartsValue z 1 - chartsValue z 0 at hd
      by_cases h0 : 0 ≤ j
      · rw [chartValue_eq_zero_of y 1 (Or.inr ⟨rfl, by omega⟩),
          chartValue_eq_zero_of z 1 (Or.inr ⟨rfl, by omega⟩)] at hd ⊢
        exact ⟨by linear_combination hd, rfl⟩
      · rw [chartValue_eq_zero_of y 0 (Or.inl ⟨rfl, by omega⟩),
          chartValue_eq_zero_of z 0 (Or.inl ⟨rfl, by omega⟩)] at hd ⊢
        exact ⟨rfl, by linear_combination -hd⟩
    intro i
    fin_cases i
    exacts [hz.1, hz.2]
  · rintro ⟨h0, hk⟩ hinj
    obtain ⟨y, hy, -⟩ := exists_chartValue (k := k) (j := j) (pos := chartPos)
      (hpos := fun hS h => chartPos_mono hS h) (fun _ => 1)
      fun i hi => absurd ((hasSection_chartPos_iff k j i).2 ⟨fun _ => h0, fun _ => hk⟩) hi
    have hy0 : y = 0 := hinj (eq_of_sectionValue (by
      rw [sectionValue_d, hy, hy, sub_self, map_zero, map_zero]
      rfl))
    have := hy 0
    rw [hy0, chartValue, map_zero] at this
    exact one_ne_zero (α := ℂ) this.symm


/-! ### The order of the charts -/

section Order

open AlternatingCech

variable {ι : Type} [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- The systems at the images under the identity are the systems. -/
def pullbackIdIso [LinearOrder ι] :
    pullbackFunctor (A := Y.Modules) ((Equiv.refl ι : ι ≃ ι) : ι → ι) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun G => NatIso.ofComponents (fun t => G.mapIso (eqToIso (Finset.image_id (s := t))))
      fun f => (G.map_comp _ _).symm.trans ((congrArg G.map (Subsingleton.elim _ _)).trans
        (G.map_comp _ _)))
    fun α => by
      ext t : 2
      exact (α.naturality _).symm

/-- Two orders of the charts give isomorphic pushforward functors. -/
theorem nonempty_derivedPushforwardSnd_iso_of_orders (o o' : LinearOrder ι) :
    Nonempty ((letI := o; derivedPushforwardSnd X Y) ≅
      (letI := o'; derivedPushforwardSnd X Y)) := by
  let S : CochainComplex (X.prod Y).Modules ℤ ⥤ Finset ι ⥤ CochainComplex Y.Modules ℤ :=
    system (sndSystem chartPos fun hS h => chartPos_mono hS h)
  let C : (Finset ι ⥤ CochainComplex Y.Modules ℤ) ⥤ CochainComplex Y.Modules ℤ :=
    letI := o; cech ι Y.Modules
  let C' : (Finset ι ⥤ CochainComplex Y.Modules ℤ) ⥤ CochainComplex Y.Modules ℤ :=
    letI := o'; cech ι Y.Modules
  let P : (Finset ι ⥤ CochainComplex Y.Modules ℤ) ⥤ Finset ι ⥤ CochainComplex Y.Modules ℤ :=
    letI := o; pullbackFunctor ((Equiv.refl ι : ι ≃ ι) : ι → ι)
  have h₁ : CochainComplex.MapsQuasiIsos (S ⋙ C) :=
    letI := o; inferInstanceAs (CochainComplex.MapsQuasiIsos (pushforwardComplex X Y))
  have h₂ : CochainComplex.MapsQuasiIsos (S ⋙ C') :=
    letI := o'; inferInstanceAs (CochainComplex.MapsQuasiIsos (pushforwardComplex X Y))
  let e : S ⋙ P ⋙ C' ≅ S ⋙ C' := Functor.isoWhiskerLeft S
    (Functor.isoWhiskerRight (letI := o; pullbackIdIso Y) C' ≪≫ Functor.leftUnitor _)
  have : CochainComplex.MapsQuasiIsos (S ⋙ P ⋙ C') :=
    ⟨fun f _ => by
      have : QuasiIso (C'.map (S.map f)) := h₂.quasiIso_map f
      exact quasiIso_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app _).symm (e.app _).symm
        (e.inv.naturality f).symm)⟩
  exact ⟨descendEquivIso (o := o) (o' := o') (Equiv.refl ι) S ≪≫ CochainComplex.descendNatIso e⟩

end Order

end AlgebraicGeometry.GradedRingDiagram.PushforwardSanity

end
