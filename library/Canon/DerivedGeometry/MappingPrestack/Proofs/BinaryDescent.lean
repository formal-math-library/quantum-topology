import Canon.DerivedGeometry.MappingPrestack.Proofs.CoverSquare
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Descent of arrows out of an algebra along a cover by two basic opens

Over a field of characteristic zero maps into the arrows out of a semifree algebra descend along
the cover of every semifree algebra by two basic opens: the square of models of the cover is
initial in the three pieces and goes to a homotopy pullback of mapping spaces.

## Main results

* `DerivedGeometry.restricts_unitArrows_pair`: descent along two elements with sum one.
-/

universe u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Opposite SSet InfinityCat InfinityCat.LeftLocalization CoherentNerve
open CommDGAlgCat (zeroCycles zeroBoundaries)

noncomputable section

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

section Initial

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- An arrow with the edge of a coCartesian universal inversion is initial among the arrows that
invert the element. -/
theorem isStronglyInitial_of_invertsUniversally [SSet.InnerFibration π] {s t : B _⦋0⦌}
    (e : SSet.Edge s t) (he : IsCoCartesianEdge π e.edge) (r : pointRing π (𝟙 B) s)
    (hr : InvertsUniversally (edgeMap π e) r) (a : (slice s) _⦋0⦌)
    (ha : (sliceEdge a).edge = e.edge) :
    ∃ h : a ∈ unitArrows π ![r], IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex (slice s) (unitArrows π ![r]) : SSet.{u + 1}))
      ⟨a, (vertex_mem_fullSubcomplex_iff _).2 h⟩ := by
  obtain ⟨c, hc, hce, hinit⟩ := exists_isStronglyInitial_unitArrows π e he r hr.1 hr.2
  obtain rfl := eq_of_sliceEdge_eq (hce.trans ha.symm)
  exact ⟨hc, hinit⟩

/-- The arrows inverting a product invert both factors. -/
theorem unitArrows_inter {s : B _⦋0⦌} (g h : pointRing π (𝟙 B) s) :
    unitArrows π ![g] ∩ unitArrows π ![h] = unitArrows π ![g * h] := by
  ext a
  simp only [unitArrows, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.exists_fin_one,
    Matrix.cons_val_fin_one, map_mul, IsUnit.mul_iff]

/-- The arrows inverting one of two elements. -/
theorem unitArrows_union {s : B _⦋0⦌} (g h : pointRing π (𝟙 B) s) :
    unitArrows π ![g] ∪ unitArrows π ![h] = unitArrows π ![g, h] := by
  ext a
  simp [unitArrows, Fin.exists_fin_two]

/-- A strongly initial vertex of a full simplicial subset gives a left anodyne point. -/
theorem leftAnodyne_of_isStronglyInitial {L : SSet.{u + 1}} {P Q : Set (L _⦋0⦌)} (hPQ : P = Q)
    {v : L _⦋0⦌} {hv : v ∈ P}
    (h : IsStronglyInitial (X := (InfinityCat.fullSubcomplex L P : SSet.{u + 1}))
      ⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩)
    (t : (Δ[0] : SSet.{u + 1}) ⟶ (InfinityCat.fullSubcomplex L Q : SSet.{u + 1}))
    (ht : SSet.yonedaEquiv (t ≫ (InfinityCat.fullSubcomplex L Q).ι) = v) : SSet.leftAnodyne t := by
  subst hPQ
  have e : t = SSet.yonedaEquiv.symm
      (⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩ :
        (InfinityCat.fullSubcomplex L P : SSet.{u + 1}) _⦋0⦌) :=
    SSet.yonedaEquiv.eq_symm_apply.2 (Subtype.ext ht)
  rw [e]
  exact h.leftAnodyne

/-- The inclusion of the full simplicial subset on all vertices is left anodyne. -/
theorem leftAnodyne_ι_of_forall_mem {L : SSet.{u + 1}} {P : Set (L _⦋0⦌)} (h : ∀ z, z ∈ P) :
    SSet.leftAnodyne (InfinityCat.fullSubcomplex L P).ι := by
  have e : InfinityCat.fullSubcomplex L P = (⊤ : L.Subcomplex) :=
    top_unique fun m z _ v ↦ h _
  rw [e]
  exact SSet.leftAnodyne.of_isIso _

end Initial

variable {k : Type u} [Field k] [CharZero k]

/-- The cone on a square of maps of semifree algebras given by a map to its first corner. -/
def cornerCone {R : (semifreeAlgebras k).Obj} {S : Fin 2 × Fin 2 ⥤ (semifreeAlgebras k).Obj}
    (i : R ⟶ S.obj (0, 0)) : (Functor.const (Fin 2 × Fin 2)).obj R ⟶ S where
  app c := i ≫ S.map (homOfLE ⟨Fin.zero_le _, Fin.zero_le _⟩)
  naturality c d f := by
    exact (Category.id_comp _).trans ((congrArg (i ≫ ·) ((congrArg S.map
      (Subsingleton.elim _ _)).trans (S.map_comp _ _))).trans (Category.assoc _ _ _).symm)

/-- **Descent along a cover by two basic opens.** Maps into the arrows out of a semifree algebra
descend along the arrows that invert one of two elements with sum one. -/
theorem restricts_unitArrows_pair (T : (semifreeAlgebras k).Obj) (s : (DGAlgebra k) _⦋0⦌)
    (g h : pointRing (dgAlgebraPiZero k) (𝟙 _) s) (hgh : g + h = 1) :
    Restricts (subι (sliceEnd s)
      (InfinityCat.fullSubcomplex _ (unitArrows (dgAlgebraPiZero k) ![g, h])))
      (Over.mk (sliceEnd (dgVertex T))) := by
  obtain ⟨R, rfl⟩ : ∃ R, s = dgVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero s⟩
  obtain ⟨a, rfl⟩ := exists_cycleClassAt_eq R g
  have hb : cycleClassAt R (1 - a) = h := by
    rw [← sub_eq_of_eq_add' hgh.symm]
    simp only [cycleClassAt, map_sub, map_one]
  subst hb
  obtain ⟨A, X, Y, Z, i, p, q, u, v, hpq, hu, hsurj, hker, hinv, hiso, hca, hua, hcb, hub, hcab,
    huab⟩ := exists_coverModels R a (1 - a) (by simp)
  have := innerFibration_dgAlgebraPiZero (k := k)
  have := quasicategory_dgAlgebra (k := k)
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y ↦ kanComplex_mapsUnderForms Y.1 X.2
  let c := cornerCone (R := R) (S := modelSquare p q u v hpq) (homOfMap i : R ⟶ A)
  let σ := coneSquare c
  -- the corners
  let x₀ := SSet.yonedaEquiv squareCorner.{u + 1}
  let x₁ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ upperArm.{u + 1})
  let x₂ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ lowerArm.{u + 1})
  let x₃ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ upperArm.{u + 1})
  have edge : ∀ {W : (semifreeAlgebras k).Obj} (f : R.1 ⟶ W.1) (e : R ⟶ W),
      e = homOfMap f → (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ e) = (dgEdge f).edge := by
    rintro W f e rfl
    rfl
  have e₀ : (sliceEdge (σ.app _ x₀)).edge = (dgEdge i).edge :=
    (sliceEdge_coneSquare c x₀).trans (edge i (c.app (0, 0))
      ((congrArg (_ ≫ ·) ((modelSquare p q u v hpq).map_id _)).trans (Category.comp_id _)))
  have e₁ : (sliceEdge (σ.app _ x₁)).edge = (dgEdge (i ≫ p)).edge :=
    (sliceEdge_coneSquare c x₁).trans (edge (i ≫ p) (c.app (1, 0))
      ((congrArg (_ ≫ ·) (modelSquare_map_first hpq _)).trans (homOfMap_comp i p).symm))
  have e₂ : (sliceEdge (σ.app _ x₂)).edge = (dgEdge (i ≫ q)).edge :=
    (sliceEdge_coneSquare c x₂).trans (edge (i ≫ q) (c.app (0, 1))
      ((congrArg (_ ≫ ·) (modelSquare_map_second hpq _)).trans (homOfMap_comp i q).symm))
  have e₃ : (sliceEdge (σ.app _ x₃)).edge = (dgEdge ((i ≫ p) ≫ u)).edge := by
    refine (sliceEdge_coneSquare c x₃).trans (edge ((i ≫ p) ≫ u) (c.app (1, 1)) ?_)
    refine Eq.trans (congrArg (_ ≫ ·) ?_) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (homOfMap_comp i p).symm).trans (homOfMap_comp (i ≫ p) u).symm))
    have h₀ : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) := by decide
    have h₁ : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) := by decide
    exact ((congrArg (modelSquare p q u v hpq).map (Subsingleton.elim _ _)).trans
      (Functor.map_comp _ (homOfLE h₀) (homOfLE h₁))).trans
          (congrArg₂ (· ≫ ·) (modelSquare_map_first hpq h₀) (modelSquare_map_upper hpq h₁))
  obtain ⟨hx₀, hi₀⟩ := isStronglyInitial_of_invertsUniversally (dgAlgebraPiZero k) _
    (isCoCartesianEdge_of_isInvertibleEdge innerFibration_dgAlgebraPiZero _ hinv) 1
    (invertsUniversally_one_of_isIso (edgeMap (dgAlgebraPiZero k) (dgEdge i))) _ e₀
  obtain ⟨hx₁, hi₁⟩ := isStronglyInitial_of_invertsUniversally _ _ hca _ hua _ e₁
  obtain ⟨hx₂, hi₂⟩ := isStronglyInitial_of_invertsUniversally _ _ hcb _ hub _ e₂
  obtain ⟨hx₃, hi₃⟩ := isStronglyInitial_of_invertsUniversally _ _ hcab _ huab _ e₃
  rw [← unitArrows_union]
  have hx₃' := (unitArrows_inter _ (cycleClassAt R a) (cycleClassAt R (1 - a))).ge hx₃
  let t₁ : (Δ[1] : SSet.{u + 1}) ⟶ _ := SSet.Subcomplex.lift (upperArm ≫ σ)
    (range_le_fullSubcomplex (P := unitArrows (dgAlgebraPiZero k) ![cycleClassAt R a]) _ fun z ↦ by
      obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
      fin_cases l
      · exact Set.mem_of_eq_of_mem (congrArg (σ.app _) (show upperArm.app _ _ = x₁ from Prod.ext
          (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)
            (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl))) hx₁
      · exact Set.mem_of_eq_of_mem (congrArg (σ.app _) (show upperArm.app _ _ = x₃ from Prod.ext
          (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)
            (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)))
            hx₃'.1)
  let t₂ : (Δ[1] : SSet.{u + 1}) ⟶ _ := SSet.Subcomplex.lift (lowerArm ≫ σ)
    (range_le_fullSubcomplex
      (P := unitArrows (dgAlgebraPiZero k) ![cycleClassAt R (1 - a)]) _ fun z ↦ by
      obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
      fin_cases l
      · exact Set.mem_of_eq_of_mem (congrArg (σ.app _) (show lowerArm.app _ _ = x₂ from Prod.ext
          (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
            (SSet.stdSimplex.ext _ _ fun _ ↦ rfl))) hx₂
      · exact Set.mem_of_eq_of_mem (congrArg (σ.app _) (show lowerArm.app _ _ = x₃ from Prod.ext
          (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
          (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl))) hx₃'.2)
  let t₀ : (Δ[0] : SSet.{u + 1}) ⟶ _ :=
    SSet.Subcomplex.lift (stdSimplex.δ (0 : Fin 2) ≫ upperArm ≫ σ)
    (range_le_fullSubcomplex (P := unitArrows (dgAlgebraPiZero k) ![cycleClassAt R a] ∩
      unitArrows (dgAlgebraPiZero k) ![cycleClassAt R (1 - a)]) _ fun z ↦ by
      obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
      fin_cases l
      exact Set.mem_of_eq_of_mem (congrArg (σ.app _) (Prod.ext
        (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
        (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl))) hx₃')
  have huniv : ∀ z, z ∈ unitArrows (dgAlgebraPiZero k)
      ![(1 : pointRing (dgAlgebraPiZero k) (𝟙 _) (dgVertex R))] := fun z ↦
    ⟨0, by simp only [Matrix.cons_val_fin_one, map_one, isUnit_one]⟩
  refine restricts_union_of_square (sliceEnd _) (leftFibrations_sliceEnd _)
    (mem_unitArrows_of_edge _)
    (mem_unitArrows_of_edge _) σ squareCorner leftAnodyne_squareCorner ?_
    upperArm lowerArm δ_zero_upperArm t₁ (SSet.Subcomplex.lift_ι _ _) ?_
    t₂ (SSet.Subcomplex.lift_ι _ _) ?_ t₀ (SSet.Subcomplex.lift_ι _ _) ?_ ?_
  · have e : squareCorner ≫ σ = SSet.Subcomplex.lift (squareCorner ≫ σ)
        (range_le_fullSubcomplex (P := unitArrows (dgAlgebraPiZero k)
          ![(1 : pointRing (dgAlgebraPiZero k) (𝟙 _) (dgVertex R))]) _ fun _ ↦ huniv _) ≫
        (InfinityCat.fullSubcomplex _ _).ι := (SSet.Subcomplex.lift_ι _ _).symm
    refine Eq.subst (motive := fun f => SSet.leftAnodyne f) e.symm ?_
    refine SSet.leftAnodyne.comp_mem _ _
      (leftAnodyne_of_isStronglyInitial rfl (hv := hx₀) hi₀ _
        (congrArg SSet.yonedaEquiv (SSet.Subcomplex.lift_ι _ _))) ?_
    exact leftAnodyne_ι_of_forall_mem huniv
  · exact leftAnodyne_of_isStronglyInitial rfl (hv := hx₁) hi₁ _
      (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))))
  · exact leftAnodyne_of_isStronglyInitial rfl (hv := hx₂) hi₂ _
      (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))))
  · exact leftAnodyne_of_isStronglyInitial (unitArrows_inter _ _ _).symm (hv := hx₃) hi₃ _
      (congrArg SSet.yonedaEquiv (SSet.Subcomplex.lift_ι _ _))
  · exact isWeakEquivalence_square_precomp_dg hpq T hu hsurj hker _ (coneSquare_sliceEnd c)

end DerivedGeometry

end
