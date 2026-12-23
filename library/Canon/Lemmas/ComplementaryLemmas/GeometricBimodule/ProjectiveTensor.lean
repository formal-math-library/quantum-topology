import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Projective
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Unit

/-!
# Tensor products with projective modules

A projective graded left module has a dual basis, since it is a direct summand of a sum of shifted
copies of the ring.  The tensor products of the elements of two dual bases are a dual basis, so the
tensor product of a geometric bimodule and a projective module is projective.
-/

open CategoryTheory TangleB KhovanovArc
open Published.Links.ArcAlgebra (arcEquiv arcEquiv_mul arcEquiv_mem_grading_iff)

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {k m n : ℕ}

namespace DualBasis

variable {M : Khovanov.ArcBimodule k m} {N : Khovanov.ArcBimodule m n} (b : DualBasis M)
  (c : DualBasis N)

/-- The coefficients of a tensor product. -/
def tensorCoeff (p : b.ι × c.ι) :
    (GeometricBimodule.tensor M N).carrier →ₗ[ℤ] Khovanov.ArcRing k :=
  balancedLift ((M.actRight.compl₂ (c.coeff p.2)).compr₂ (b.coeff p.1)) fun v x w => by
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply]
    rw [← M.actRight_mul, c.coeff_act]

/-- A dual basis of a tensor product. -/
def tensor : DualBasis (tensor M N) where
  ι := b.ι × c.ι
  fintype := inferInstance
  degree p := b.degree p.1 + c.degree p.2
  elt p := tmul M N (b.elt p.1) (c.elt p.2)
  coeff := b.tensorCoeff c
  elt_mem p := tmul_mem (b.elt_mem p.1) (c.elt_mem p.2)
  coeff_mem p j v hv := by
    refine (Submodule.span_le (p := (Khovanov.arcRingGrading k _).comap (b.tensorCoeff c p))).2
      ?_ hv
    rintro _ ⟨r, s, v', hv', w', hw', rfl, rfl⟩
    have h := b.coeff_mem p.1 _ _ (M.actRight_mem r _ v' _ hv' (c.coeff_mem p.2 s w' hw'))
    rwa [show r + (s - c.degree p.2) - b.degree p.1 = r + s - (b.degree p.1 + c.degree p.2) by
      ring] at h
  coeff_act p x := tensor_congr
    (f := (b.tensorCoeff c p).comp ((GeometricBimodule.tensor M N).actLeft x))
    (g := (_root_.ArcAlgebra.mul (Khovanov.comul ℤ) x).comp (b.tensorCoeff c p)) fun v w =>
      (congrArg (b.coeff p.1) (M.act_comm x v (c.coeff p.2 w)).symm).trans (b.coeff_act p.1 x _)
  sum_eq := by
    have h1 : ∀ u y, ∑ i, tmul M N (M.actLeft (b.coeff i u) (b.elt i)) y = tmul M N u y := by
      intro u y
      have h := congrArg (fun x => tmul M N x y) (b.sum_eq u)
      rwa [map_sum, LinearMap.sum_apply] at h
    have h : ∀ v w, ∑ p : b.ι × c.ι, (GeometricBimodule.tensor M N).actLeft
        (b.tensorCoeff c p (tmul M N v w)) (tmul M N (b.elt p.1) (c.elt p.2)) = tmul M N v w := by
      intro v w
      rw [Fintype.sum_prod_type_right]
      refine (Finset.sum_congr rfl fun j _ => (h1 (M.actRight v (c.coeff j w)) (c.elt j)).trans
        (tmul_act v (c.coeff j w) (c.elt j))).trans
        ((map_sum (tmul M N v) _ _).symm.trans (congrArg (tmul M N v) (c.sum_eq w)))
    let F : (GeometricBimodule.tensor M N).carrier →ₗ[ℤ] (GeometricBimodule.tensor M N).carrier :=
      ∑ p : b.ι × c.ι, ((GeometricBimodule.tensor M N).actLeft.flip
        (tmul M N (b.elt p.1) (c.elt p.2))).comp (b.tensorCoeff c p)
    have hF : ∀ x, F x = ∑ p : b.ι × c.ι, (GeometricBimodule.tensor M N).actLeft
        (b.tensorCoeff c p x) (tmul M N (b.elt p.1) (c.elt p.2)) := fun x =>
      LinearMap.sum_apply _ _ x
    exact fun v => (hF v).symm.trans
      (tensor_congr (f := F) (g := LinearMap.id) (fun v w => (hF _).trans (h v w)) v)

/-- A direct summand of a module with a dual basis has a dual basis. -/
def retract {h : Module.Finite ℤ M.carrier} {P : Khovanov.ArcModule k} (i : P ⟶ toModule M h)
    (p : toModule M h ⟶ P) (hip : i ≫ p = 𝟙 P) : DualBasis (ofModule P) where
  ι := b.ι
  fintype := inferInstance
  degree := b.degree
  elt j := p.1 (b.elt j)
  coeff j := (b.coeff j).comp i.1
  elt_mem j := p.2.2 _ _ (b.elt_mem j)
  coeff_mem _ r _ hv := b.coeff_mem _ r _ (i.2.2 r _ hv)
  coeff_act j x v := (congrArg (b.coeff j) (i.2.1 x v)).trans (b.coeff_act j x _)
  sum_eq v := (Finset.sum_congr rfl fun _ _ => (p.2.1 _ _).symm).trans
    ((map_sum p.1 _ _).symm.trans ((congrArg p.1 (b.sum_eq (i.1 v))).trans
      (congrArg (fun f => f.1 v) hip)))

end DualBasis

/-- The arc ring has a finitely generated group of elements. -/
theorem finite_unitBimodule (n : ℕ) : Module.Finite ℤ (unitBimodule n).carrier :=
  have : Module.Finite ℤ (codeBimodule (vertical n) (verticalState n)).carrier :=
    inferInstanceAs (Module.Finite ℤ (Generator (vertical n) (verticalState n) → ℤ))
  Module.Finite.equiv (verticalEquiv n)

/-- The arc ring has a dual basis. -/
def unitDualBasis (n : ℕ) : DualBasis (unitBimodule n) :=
  (codeDualBasis (isMirror_reflect (vertical n) (verticalState n)).symm).ofIso (verticalIso n)

/-- The map from the shifted ring to a module that takes the unit to a homogeneous element. -/
def unitTo {P : Khovanov.ArcModule n} {d : ℤ} {a : P.carrier} (ha : a ∈ P.grading d) :
    toModule ((Khovanov.ArcBimodule.shift d).obj (unitBimodule n)) (finite_unitBimodule n) ⟶ P :=
  ⟨P.act.flip a, fun x v => P.act_mul x v a, fun j v hv => by
    have h := P.act_mem (j - d) d v a hv ha
    rwa [sub_add_cancel] at h⟩

/-- Finitely many homogeneous elements of a module lie in the image of a module with a dual
basis. -/
theorem exists_hom_of_finset {P : Khovanov.ArcModule n} (S : Finset P.carrier)
    (hS : ∀ a ∈ S, ∃ d, a ∈ P.grading d) :
    ∃ (G : Khovanov.ArcBimodule n n) (_ : DualBasis G) (h : Module.Finite ℤ G.carrier)
      (f : toModule G h ⟶ P), ∀ a ∈ S, ∃ x, f.1 x = a := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨Khovanov.ArcBimodule.zero n n, DualBasis.zero,
      inferInstanceAs (Module.Finite ℤ PUnit), 0, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a S _ ih =>
    obtain ⟨G, b, h, f, hf⟩ := ih fun a ha => hS a (Finset.mem_insert_of_mem ha)
    obtain ⟨d, ha⟩ := hS a (Finset.mem_insert_self a S)
    have h1 : Module.Finite ℤ ((Khovanov.ArcBimodule.shift d).obj (unitBimodule n)).carrier :=
      finite_unitBimodule n
    refine ⟨((Khovanov.ArcBimodule.shift d).obj (unitBimodule n)).prod G,
      ((unitDualBasis n).shift d).prod b, Module.Finite.prod,
      ⟨LinearMap.coprod (unitTo ha).1 f.1, fun x v => ?_, fun j v hv => ?_⟩, fun c hc => ?_⟩
    · exact (congrArg₂ (· + ·) ((unitTo ha).2.1 x v.1) (f.2.1 x v.2)).trans (map_add _ _ _).symm
    · exact add_mem ((unitTo ha).2.2 j _ (Submodule.mem_prod.1 hv).1)
        (f.2.2 j _ (Submodule.mem_prod.1 hv).2)
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact ⟨(_root_.ArcAlgebra.one ℤ (DualNumber ℤ) n, 0),
          (congrArg₂ (· + ·) (P.act_one c) (map_zero f.1)).trans (add_zero c)⟩
      · obtain ⟨x, rfl⟩ := hf c hc
        exact ⟨(0, x), (congrArg₂ (· + ·) (map_zero (unitTo ha).1) rfl).trans (zero_add _)⟩

/-- **A projective module has a dual basis.** -/
theorem nonempty_dualBasis_ofModule {P : Khovanov.ArcModule n} (hP : Projective P) :
    Nonempty (DualBasis (ofModule P)) := by
  have h1 : (Submodule.span ℤ {a : P.carrier | ∃ d, a ∈ P.grading d}) = ⊤ :=
    eq_top_iff.2 (P.isInternal.submodule_iSup_eq_top.ge.trans
      (iSup_le fun d a ha => Submodule.subset_span ⟨d, ha⟩))
  have h2 : (Submodule.span ℤ {a : P.carrier | ∃ d, a ∈ P.grading d}).FG :=
    h1 ▸ P.finite.fg_top
  obtain ⟨S, hS, hS'⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.1 h2
  obtain ⟨G, b, h, f, hf⟩ := exists_hom_of_finset S hS
  have hs : Function.Surjective f.1 := LinearMap.range_eq_top.1 (eq_top_iff.2
    ((h1.symm.trans hS').le.trans (Submodule.span_le.2 hf)))
  have := epi_of_surjective f hs
  exact ⟨b.retract (Projective.factorThru (𝟙 P) f) f (Projective.factorThru_comp _ _)⟩

/-- **The tensor product of a geometric bimodule and a projective module is projective.** -/
theorem projective_moduleFunctor (M : Khovanov.GeometricBimodule m n) {P : Khovanov.ArcModule n}
    (hP : Projective P) : Projective (((moduleFunctor m n).obj M).obj P) :=
  ((nonempty_dualBasis M.property).some.tensor (nonempty_dualBasis_ofModule hP).some).projective _

end ComplementaryLemmas.GeometricBimodule
