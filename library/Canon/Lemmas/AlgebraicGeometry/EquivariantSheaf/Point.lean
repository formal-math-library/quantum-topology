import Canon.AlgebraicGeometry.EquivariantSheaf.Basic
import Canon.Lemmas.Algebra.Homology.DerivedCategory.GradedVectorPoint

/-!
# Equivariant sheaves on a point

Modules on the point with trivial action are complex vector spaces graded by weight, the coherent
ones those of finite total dimension. So an object of the bounded derived category of equivariant
coherent sheaves on a point is determined up to isomorphism by the dimensions of its bigraded
cohomology, every finitely supported family of dimensions occurs, and the object is the finite sum
of lines of pure weight in single degrees.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.pointEquivalence`
* `AlgebraicGeometry.GradedRingDiagram.isCoherent_point_iff`
* `AlgebraicGeometry.GradedRingDiagram.nonempty_iso_iff_finrank_point`
* `AlgebraicGeometry.GradedRingDiagram.nonempty_biproduct_lines_iso_point`
* `AlgebraicGeometry.GradedRingDiagram.exists_object_point`
-/

open CategoryTheory Limits LaurentPolynomial LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

/-- The scalar of a morphism between weights of a point. -/
def pointScalar {A B : point.Site} (f : A ⟶ B) : ℂ := f.1

theorem pointScalar_comp {A B D : point.Site} (f : A ⟶ B) (g : B ⟶ D) :
    pointScalar (f ≫ g) = pointScalar f * pointScalar g :=
  (Site.compVal_eq f.2.2 g.1 le_rfl : _)

theorem pointScalar_id (A : point.Site) : pointScalar (𝟙 A) = 1 := rfl

theorem pointScalar_smul_add {A B : point.Site} (r : ℂ) (f g : A ⟶ B) :
    pointScalar (r • f + g) = r • pointScalar f + pointScalar g := rfl

/-- A morphism between two different weights is zero. -/
theorem pointScalar_eq_zero {A B : point.Site} (h : A.wt ≠ B.wt) (f : A ⟶ B) :
    pointScalar f = 0 := by
  have key : ∀ (r : ℂ) (d : ℤ), d ≠ 0 → Algebra.ofId ℂ ℂ[T;T⁻¹] r = C r * T d → r = 0 := by
    intro r d hd hr
    have h0 := congrArg (fun p : ℂ[T;T⁻¹] => p.coeff 0) hr
    simpa [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply, coeff_C_mul_T, Ne.symm hd]
      using h0
  exact key _ _ (by omega) ((mem_piece _).1 f.2.1)

/-- A morphism of the point between equal weights is a multiple of the identity. -/
theorem eq_pointScalar_smul_id {A : point.Site} (f : A ⟶ A) : f = pointScalar f • 𝟙 A :=
  Subtype.ext (mul_one (f.1 : ℂ)).symm

/-- Modules on a point take zero to zero. -/
theorem map_zero_point (M : point.Modules) {A B : point.Site} :
    M.obj.map (0 : A ⟶ B) = 0 := by
  have h := M.property (1 : ℂ) (0 : A ⟶ B) 0
  simpa using h

/-- The weight spaces of a module on a point. -/
def pointPieces : point.Modules ⥤ GradedObject ℤ (ModuleCat.{0} ℂ) where
  obj M j := M.obj.obj ⟨PUnit.unit, j⟩
  map φ j := φ.hom.app ⟨PUnit.unit, j⟩

/-- The module on a point with given weight spaces. -/
def pointModule : GradedObject ℤ (ModuleCat.{0} ℂ) ⥤ point.Modules where
  obj V :=
    { obj :=
        { obj := fun A => V A.wt
          map := fun {A B} f =>
            if h : A.wt = B.wt then pointScalar f • eqToHom (congrArg V h) else 0
          map_id := fun A => by simp [pointScalar_id]
          map_comp := fun {A B D} f g => by
            by_cases h : A.wt = B.wt
            · by_cases h' : B.wt = D.wt
              · rw [dif_pos h, dif_pos h', dif_pos (h.trans h'), pointScalar_comp]
                simp [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
              · rw [dif_neg h', comp_zero]
                split_ifs
                · rw [pointScalar_comp, pointScalar_eq_zero h' g, mul_zero, zero_smul]
                · rfl
            · rw [dif_neg h, zero_comp]
              split_ifs
              · rw [pointScalar_comp, pointScalar_eq_zero h f, zero_mul, zero_smul]
              · rfl }
      property := fun A B r f g => by
        by_cases h : A.wt = B.wt
        · simp only [dif_pos h, pointScalar_smul_add, add_smul, smul_assoc]
        · simp only [dif_neg h, smul_zero, add_zero] }
  map φ := ObjectProperty.homMk
    { app := fun A => φ A.wt
      naturality := fun A B f => by
        by_cases h : A.wt = B.wt
        · obtain ⟨u, a⟩ := A
          obtain ⟨v, b⟩ := B
          obtain rfl : a = b := h
          simp [Linear.smul_comp, Linear.comp_smul]
        · simp [dif_neg h] }

/-- **Modules on a point are graded vector spaces.** -/
def pointEquivalence : point.Modules ≌ GradedObject ℤ (ModuleCat.{0} ℂ) where
  functor := pointPieces
  inverse := pointModule
  unitIso := NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    (NatIso.ofComponents (fun A => Iso.refl (M.obj.obj A)) fun {A B} f => by
      obtain ⟨u, a⟩ := A
      obtain ⟨v, b⟩ := B
      by_cases h : a = b
      · subst h
        obtain rfl : u = v := Subsingleton.elim _ _
        have hM := M.property (pointScalar f) (𝟙 (⟨u, a⟩ : point.Site)) 0
        rw [add_zero, map_zero_point, add_zero, ← eq_pointScalar_smul_id] at hM
        simp [pointPieces, pointModule, hM]
      · have hf : f = 0 := Subtype.ext (pointScalar_eq_zero h f)
        subst hf
        simp [pointPieces, pointModule, map_zero_point, h]))
  counitIso := NatIso.ofComponents (fun V => GradedObject.isoMk _ _ fun j => Iso.refl (V j))

/-- A morphism acts between equal weights by its scalar. -/
theorem map_point_apply (M : point.Modules) {u : PUnit} {j : ℤ}
    (f : (⟨u, j⟩ : point.Site) ⟶ ⟨u, j⟩) (x : M.obj.obj (⟨u, j⟩ : point.Site)) :
    M.obj.map f x = pointScalar f • x := by
  have hM := M.property (pointScalar f) (𝟙 (⟨u, j⟩ : point.Site)) 0
  rw [add_zero, map_zero_point, add_zero, ← eq_pointScalar_smul_id] at hM
  rw [hM]
  simp

/-- A module on a point is coherent exactly when its total dimension is finite. -/
theorem isCoherent_point_iff (M : point.Modules) :
    IsCoherent M ↔ (∀ j, Module.Finite ℂ (pointEquivalence.functor.obj M j)) ∧
      ∃ t : Finset ℤ, ∀ j ∉ t, Module.finrank ℂ (pointEquivalence.functor.obj M j) = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨a, b', w, v, x, c, hgen⟩ := h PUnit.unit
    let gen (j : ℤ) (i : Fin a) : M.obj.obj (⟨PUnit.unit, j⟩ : point.Site) :=
      if h : w i = j then (M.obj.map
        (eqToHom (by rw [h]) : (⟨PUnit.unit, w i⟩ : point.Site) ⟶ ⟨PUnit.unit, j⟩)) (x i) else 0
    have hspan : ∀ j, Submodule.span ℂ (Set.range (gen j)) = ⊤ := by
      refine fun j => top_le_iff.1 fun y _ => ?_
      obtain ⟨f, rfl⟩ := (hgen ⟨PUnit.unit, j⟩ le_rfl).1 y
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hij : w i = j
      · subst hij
        rw [map_point_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp [gen]⟩)
      · rw [show f i = 0 from Subtype.ext (pointScalar_eq_zero hij (f i)), map_zero_point]
        exact zero_mem _
    refine ⟨fun j => Module.Finite.of_fg_top
      (Submodule.fg_def.2 ⟨_, Set.finite_range (gen j), hspan j⟩), Finset.univ.image w,
      fun j hj => ?_⟩
    have : Subsingleton (pointEquivalence.functor.obj M j) := by
      refine subsingleton_of_forall_eq 0 fun y => ?_
      have h0 : Submodule.span ℂ (Set.range (gen j)) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨i, rfl⟩
        exact dif_neg fun e => hj (Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩)
      have htop := (hspan j).symm.trans h0
      have hy : y ∈ (⊤ : Submodule ℂ (M.obj.obj (⟨PUnit.unit, j⟩ : point.Site))) := trivial
      rw [htop] at hy
      exact (Submodule.mem_bot ℂ).1 hy
    exact Module.finrank_zero_of_subsingleton
  · rintro ⟨hfin, t, ht⟩ ⟨⟩
    let V (j : ℤ) : ModuleCat.{0} ℂ := M.obj.obj (⟨PUnit.unit, j⟩ : point.Site)
    have hfin' : ∀ j, Module.Finite ℂ (V j) := hfin
    let ι := Σ j : t, Fin (Module.finrank ℂ (V j.1))
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let b (j : ℤ) := Module.finBasis ℂ (V j)
    refine ⟨Fintype.card ι, 0, fun i => (e i).1.1, Fin.elim0, fun i => b _ (e i).2,
      fun _ j => j.elim0, ?_⟩
    rintro ⟨⟨⟩, k⟩ -
    -- the morphisms from the generators are their scalars
    have hsum : ∀ (hk : k ∈ t) (f : ∀ i, (⟨PUnit.unit, (e i).1.1⟩ : point.Site) ⟶
        ⟨PUnit.unit, k⟩), ∑ i, M.obj.map (f i) (b _ (e i).2) =
          ∑ r, pointScalar (f (e.symm ⟨⟨k, hk⟩, r⟩)) • b k r := by
      intro hk f
      rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma, Finset.sum_eq_single ⟨k, hk⟩]
      · refine Finset.sum_congr rfl fun r _ => ?_
        have key : ∀ (p : ι), p = ⟨⟨k, hk⟩, r⟩ → ∀ g : (⟨PUnit.unit, p.1.1⟩ : point.Site) ⟶
            ⟨PUnit.unit, k⟩, M.obj.map g (b _ p.2) = pointScalar g • b k r := by
          rintro _ rfl g
          exact map_point_apply M g _
        exact key _ (e.apply_symm_apply _) _
      · intro j _ hj
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : (e (e.symm ⟨j, r⟩)).1.1 ≠ k := by
          rw [e.apply_symm_apply]
          exact fun h => hj (Subtype.ext h)
        rw [show f (e.symm ⟨j, r⟩) = 0 from Subtype.ext (pointScalar_eq_zero hne _),
          map_zero_point]
        rfl
      · simp
    refine ⟨fun y => ?_, fun f => ⟨fun h => ⟨fun j => j.elim0, fun i => ?_⟩, ?_⟩⟩
    · by_cases hk : k ∈ t
      · let g : ∀ p : ι, (⟨PUnit.unit, p.1.1⟩ : point.Site) ⟶ ⟨PUnit.unit, k⟩ := fun p =>
          if h : p.1.1 = k then
            (b k).repr y ⟨p.2.val, h ▸ p.2.isLt⟩ • eqToHom (by rw [h]) else 0
        refine ⟨fun i => g (e i), (hsum hk _).trans (Eq.trans ?_ ((b k).sum_repr y))⟩
        refine Finset.sum_congr rfl fun r _ => ?_
        have key : ∀ p : ι, p = ⟨⟨k, hk⟩, r⟩ → pointScalar (g p) = (b k).repr y r := by
          rintro _ rfl
          simp only [g, dif_pos]
          exact mul_one _
        rw [key _ (e.apply_symm_apply _)]
      · have : Subsingleton (V k) :=
          (Module.finrank_zero_iff (R := ℂ) (M := V k)).1 (ht k hk)
        exact ⟨fun _ => 0, Subsingleton.elim (α := V k) _ _⟩
    · rw [Finset.sum_eq_zero (fun j _ => j.elim0)]
      by_cases hi : (e i).1.1 = k
      · have hk : k ∈ t := hi ▸ (e i).1.2
        let r : Fin (Module.finrank ℂ (V k)) := ⟨(e i).2.val, hi ▸ (e i).2.isLt⟩
        have h0 := Fintype.linearIndependent_iff.1 (b k).linearIndependent
          (fun r => pointScalar (f (e.symm ⟨⟨k, hk⟩, r⟩))) ((hsum hk f).symm.trans h) r
        have hp : e i = ⟨⟨k, hk⟩, r⟩ :=
          Sigma.ext (Subtype.ext hi)
            ((Fin.heq_ext_iff (congrArg (fun j => Module.finrank ℂ (V j)) hi)).2 rfl)
        refine Subtype.ext ?_
        have hi' : e.symm ⟨⟨k, hk⟩, r⟩ = i := by rw [← hp, e.symm_apply_apply]
        exact hi' ▸ h0
      · exact Subtype.ext (pointScalar_eq_zero hi (f i))
    · rintro ⟨g, hg⟩
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hg i, Finset.sum_eq_zero fun j _ => j.elim0, map_zero_point]
      rfl

/-- The weight `j` part of the cohomology in degree `i` on a point. -/
abbrev pointWeightPiece (A : DerivedCategory point.Modules) (i j : ℤ) : ModuleCat.{0} ℂ :=
  DerivedCategory.weightPiece pointEquivalence A i j

/-- Bounded coherent cohomology on a point is finitely supported and finite dimensional. -/
theorem finite_of_isBoundedCoherent_point {A : DerivedCategory point.Modules}
    (hA : isBoundedCoherent point A) :
    (∀ i j, Module.Finite ℂ (pointWeightPiece A i j)) ∧ ∃ s t : Finset ℤ,
      (∀ i ∉ s, IsZero ((DerivedCategory.homologyFunctor point.Modules i).obj A)) ∧
      ∀ i, ∀ j ∉ t, Module.finrank ℂ (pointWeightPiece A i j) = 0 := by
  classical
  obtain ⟨⟨a, b, hab⟩, hcoh⟩ := hA
  refine ⟨fun i j => ((isCoherent_point_iff _).1 (hcoh i)).1 j, Finset.Icc a b, ?_⟩
  choose t ht using fun i => ((isCoherent_point_iff _).1 (hcoh i)).2
  have hs : ∀ i ∉ Finset.Icc a b,
      IsZero ((DerivedCategory.homologyFunctor point.Modules i).obj A) := fun i hi =>
    hab i (by simp at hi; omega)
  refine ⟨(Finset.Icc a b).biUnion t, hs, fun i j hj => ?_⟩
  by_cases hi : i ∈ Finset.Icc a b
  · exact ht i j fun h => hj (Finset.mem_biUnion.2 ⟨i, hi, h⟩)
  · have h0 : IsZero (pointWeightPiece A i j) := (IsZero.iff_id_eq_zero _).2
      (congrArg (fun φ => φ.hom.app (⟨PUnit.unit, j⟩ : point.Site))
        ((hs i hi).eq_of_src (𝟙 ((DerivedCategory.homologyFunctor point.Modules i).obj A)) 0))
    have : Subsingleton (pointWeightPiece A i j) := ModuleCat.subsingleton_of_isZero h0
    exact Module.finrank_zero_of_subsingleton

/-- **Objects over a point are isomorphic when their bigraded dimensions agree.** -/
theorem nonempty_iso_iff_finrank_point (A B : BoundedCoherentDerived point) :
    Nonempty (A ≅ B) ↔ ∀ i j, Module.finrank ℂ (pointWeightPiece A.obj i j) =
      Module.finrank ℂ (pointWeightPiece B.obj i j) := by
  rw [← DerivedCategory.nonempty_iso_iff_finrank pointEquivalence
    (finite_of_isBoundedCoherent_point A.property).1
    (finite_of_isBoundedCoherent_point B.property).1]
  exact ⟨fun ⟨e⟩ => ⟨(isBoundedCoherent point).ι.mapIso e⟩,
    fun ⟨e⟩ => ⟨(isBoundedCoherent point).fullyFaithfulι.preimageIso e⟩⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- **An object over a point is a finite sum of lines**, as many in degree `i` and weight `j` as
the dimension of that part of its cohomology. -/
theorem nonempty_biproduct_lines_iso_point (A : BoundedCoherentDerived point) :
    ∃ s t : Finset ℤ, Nonempty ((⨁ fun p : (Σ i : s, Σ j : t,
        Fin (Module.finrank ℂ (pointWeightPiece A.obj i.1 j.1))) =>
      (DerivedCategory.singleFunctor point.Modules p.1.1).obj
        (pointEquivalence.inverse.obj (GradedVectorPoint.line ℂ p.2.1.1))) ≅ A.obj) := by
  obtain ⟨hfin, s, t, hs, ht⟩ := finite_of_isBoundedCoherent_point A.property
  exact ⟨s, t, DerivedCategory.nonempty_biproduct_lines_iso pointEquivalence A.obj s t hfin hs ht⟩

/-- **Every finitely supported family of dimensions occurs over a point.** -/
theorem exists_object_point (d : ℤ × ℤ →₀ ℕ) : ∃ A : BoundedCoherentDerived point,
    ∀ i j, Module.finrank ℂ (pointWeightPiece A.obj i j) = d (i, j) := by
  classical
  obtain ⟨X, hfin, hdim, hzero⟩ := DerivedCategory.exists_finrank_homology_eq pointEquivalence d
  refine ⟨⟨X, ?_, fun i => (isCoherent_point_iff _).2 ⟨hfin i, d.support.image Prod.snd,
    fun j hj => ?_⟩⟩, hdim⟩
  · obtain ⟨a, ha⟩ := (d.support.image Prod.fst).bddBelow
    obtain ⟨b, hb⟩ := (d.support.image Prod.fst).bddAbove
    refine ⟨a, b, fun i hi => hzero i fun h => ?_⟩
    rcases hi with hi | hi
    · exact absurd (ha h) (by omega)
    · exact absurd (hb h) (by omega)
  · refine (hdim i j).trans ?_
    by_contra h
    exact hj (Finset.mem_image.2 ⟨(i, j), Finsupp.mem_support_iff.2 h, rfl⟩)

end AlgebraicGeometry.GradedRingDiagram

end
