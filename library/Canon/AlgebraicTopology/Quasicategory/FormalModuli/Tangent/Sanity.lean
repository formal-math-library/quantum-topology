import Canon.AlgebraicTopology.Quasicategory.FormalModuli.Tangent
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner
import Canon.Lemmas.InfinityCat.PrLLimits.SliceFibration
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingUnique
import Canon.Lemmas.Quasicategory.MapSpace
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Tests for projective modules of rank `n` and the functor `BGL_n`
-/

namespace ComplementaryLemmas

universe w v u

open CategoryTheory Limits

noncomputable section

/-- The free module with `m` generators is projective of rank `m` only. -/
theorem isProjectiveOfRank_free_iff {R : Type u} [CommRing R] [Nontrivial R] (n m : ℕ) :
    Module.IsProjectiveOfRank n R (Fin m → R) ↔ n = m := by
  have h (p : PrimeSpectrum R) : Module.rankAtStalk (Fin m → R) p = m := by
    rw [Module.rankAtStalk_eq_finrank_of_free]
    simp
  refine ⟨fun H => ?_, fun hn => ⟨inferInstance, inferInstance, fun p => hn ▸ h p⟩⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  exact (H.2.2 p).symm.trans (h p)

section Additive

variable {T : Type u} [Category.{v} T] [Preadditive T] {e : T} {R : Type v} [CommRing R]
  (r : R ≃+* End e)

/-- The morphisms from `e` to the sum of `n` copies of `e` are the vectors with `n` entries. -/
def freeCoordinates [HasFiniteBiproducts T] (n : ℕ) :
    letI := moduleFrom r (⨁ fun _ : Fin n => e)
    (e ⟶ ⨁ fun _ : Fin n => e) ≃ₗ[R] (Fin n → R) :=
  letI := moduleFrom r (⨁ fun _ : Fin n => e)
  { toFun f i := r.symm (f ≫ biproduct.π (fun _ : Fin n => e) i)
    invFun x := biproduct.lift fun i => r (x i)
    map_add' f g := funext fun i => by
      simp only [Preadditive.add_comp, Pi.add_apply]
      exact map_add _ _ _
    map_smul' a f := funext fun i => by
      refine r.injective ?_
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply,
        mul_comm a]
      exact Category.assoc _ _ _
    left_inv f := biproduct.hom_ext _ _ fun i => by simp
    right_inv x := funext fun i => by simp }

/-- Composition through `e` is bijective on the morphisms to a sum of copies of `e`. -/
theorem bijective_composeThrough_free [HasFiniteBiproducts T] (n : ℕ) (Y : T) :
    Function.Bijective (composeThrough r Y (⨁ fun _ : Fin n => e)) := by
  let := moduleInto r Y
  let := moduleFrom r (⨁ fun _ : Fin n => e)
  have key : ∀ t : TensorProduct R (Y ⟶ e) (e ⟶ ⨁ fun _ : Fin n => e),
      ∑ i, (composeThrough r Y (⨁ fun _ : Fin n => e) t ≫ biproduct.π (fun _ : Fin n => e) i) ⊗ₜ[R]
        biproduct.ι (fun _ : Fin n => e) i = t := fun t => by
    induction t with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, Preadditive.add_comp, TensorProduct.add_tmul, Finset.sum_add_distrib, hx,
        hy]
    | tmul a f =>
      have h : ∀ i, (a ≫ f) ≫ biproduct.π (fun _ : Fin n => e) i =
          r.symm (f ≫ biproduct.π (fun _ : Fin n => e) i) • a := fun i => by
        refine (Category.assoc _ _ _).trans ?_
        exact congrArg (a ≫ ·) (r.apply_symm_apply _).symm
      have h' : ∑ i, r.symm (f ≫ biproduct.π (fun _ : Fin n => e) i) •
          biproduct.ι (fun _ : Fin n => e) i = f := by
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          ((Preadditive.comp_sum _ _ _).symm.trans
            ((congrArg (f ≫ ·) biproduct.total).trans (Category.comp_id f)))
        exact (congrArg (· ≫ biproduct.ι (fun _ : Fin n => e) i) (r.apply_symm_apply _)).trans
          (Category.assoc _ _ _)
      change ∑ i, ((a ≫ f) ≫ biproduct.π (fun _ : Fin n => e) i) ⊗ₜ[R] _ = _
      simp only [h, TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum, h']
  refine ⟨fun s t h => ?_, fun g => ⟨∑ i, (g ≫ biproduct.π (fun _ : Fin n => e) i) ⊗ₜ[R]
    biproduct.ι (fun _ : Fin n => e) i, ?_⟩⟩
  · rw [← key s, ← key t, h]
  · rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Category.assoc _ _ _) ?_
    rw [← Preadditive.comp_sum, biproduct.total, Category.comp_id]

variable [HasShift T ℤ]

include r in
/-- A sum of `n` copies of `e` is projective of rank `n`, when the endomorphisms of `e` commute. -/
theorem isProjectiveOfRankOver_free [HasFiniteBiproducts T] (n : ℕ) :
    IsProjectiveOfRankOver e n (⨁ fun _ : Fin n => e) := by
  let := moduleFrom r (⨁ fun _ : Fin n => e)
  refine ⟨R, ‹_›, r, ⟨?_, ?_, fun p => ?_⟩, fun i => bijective_composeThrough_free r n _⟩
  · exact Module.Projective.of_equiv (freeCoordinates r n).symm
  · exact Module.Finite.equiv (freeCoordinates r n).symm
  · have := p.nontrivial
    rw [Module.rankAtStalk_eq_of_equiv (freeCoordinates r n),
      Module.rankAtStalk_eq_finrank_of_free]
    simp

/-- All homotopy groups of a projective module of rank zero vanish. -/
theorem IsProjectiveOfRankOver.eq_zero {X : T} (h : IsProjectiveOfRankOver e 0 X) (i : ℤ)
    (x : e⟦i⟧ ⟶ X) : x = 0 := by
  obtain ⟨R, _, r, ⟨_, _, hr⟩, hi⟩ := h
  let := moduleFrom r X
  let := moduleInto r (e⟦i⟧)
  have : Subsingleton (e ⟶ X) :=
    (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R)).1 (funext fun p => hr p)
  obtain ⟨t, rfl⟩ := (hi i).2 x
  rw [Subsingleton.elim t 0, map_zero]

/-- A module without `π₀` that is not zero is not projective of any rank. -/
theorem not_isProjectiveOfRankOver {X : T} (hX : ∀ x : e ⟶ X, x = 0) (n : ℕ) (i : ℤ)
    (x : e⟦i⟧ ⟶ X) (hx : x ≠ 0) : ¬ IsProjectiveOfRankOver e n X := by
  rintro ⟨R, _, r, -, hi⟩
  let := moduleFrom r X
  let := moduleInto r (e⟦i⟧)
  have : Subsingleton (e ⟶ X) := ⟨fun a b => (hX a).trans (hX b).symm⟩
  obtain ⟨t, rfl⟩ := (hi i).2 x
  exact hx (by rw [Subsingleton.elim t 0, map_zero])

end Additive

section Discrete

variable {R : Type w} [CommRing R] {T : Type u} [Category.{w} T] [Preadditive T]
  (F : ModuleCat.{w} R ⥤ T) [F.Additive] [F.Full] [F.Faithful]

/-- Multiplications are the endomorphisms of a ring as a module over itself. -/
def multiplications : R ≃+* End (F.obj (ModuleCat.of R R)) :=
  RingEquiv.ofBijective
    ({  toFun s := F.map (ModuleCat.ofHom (LinearMap.lsmul R R s))
        map_one' := by
          refine Eq.trans (congrArg F.map ?_) (F.map_id _)
          ext
          simp
        map_mul' s t := by
          refine Eq.trans (congrArg F.map ?_) (F.map_comp _ _)
          ext
          simp
        map_zero' := by
          refine Eq.trans (congrArg F.map ?_) (F.map_zero _ _)
          ext
          simp
        map_add' s t := by
          refine Eq.trans (congrArg F.map ?_) F.map_add
          ext
          simp } : R →+* End (F.obj (ModuleCat.of R R)))
    ⟨fun s t h => by
      simpa using congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R => f.hom (1 : R))
        (F.map_injective h), fun f => by
      obtain ⟨g, rfl⟩ := F.map_surjective f
      refine ⟨g.hom (1 : R), congrArg F.map ?_⟩
      ext
      simp⟩

/-- The elements of a module are the morphisms from the ring. -/
def elementsEquiv (P : ModuleCat.{w} R) :
    letI := moduleFrom (multiplications F) (F.obj P)
    P ≃ₗ[R] (F.obj (ModuleCat.of R R) ⟶ F.obj P) :=
  letI := moduleFrom (multiplications F) (F.obj P)
  LinearEquiv.ofBijective
    { toFun p := F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R P p))
      map_add' p p' := by
        refine Eq.trans (congrArg F.map ?_) F.map_add
        ext
        simp
      map_smul' s p := by
        refine Eq.trans (congrArg F.map ?_) (F.map_comp _ _)
        ext
        simp }
    ⟨fun s t h => by
      simpa using congrArg (fun f : ModuleCat.of R R ⟶ P => f.hom (1 : R)) (F.map_injective h),
      fun f => by
      obtain ⟨g, rfl⟩ := F.map_surjective f
      refine ⟨g.hom (1 : R), congrArg F.map ?_⟩
      ext
      simp⟩

section Vanishing

variable {A : Type w} [CommRing A] {e Y X : T} (r : A ≃+* End e)

omit [F.Additive] [F.Full] [F.Faithful] in
/-- Composition through `e` is bijective on the morphisms out of an object isomorphic to `e`. -/
theorem bijective_composeThrough_of_iso (φ : Y ≅ e) :
    Function.Bijective (composeThrough r Y X) := by
  let := moduleInto r Y
  let := moduleFrom r X
  have key : ∀ t : TensorProduct A (Y ⟶ e) (e ⟶ X),
      φ.hom ⊗ₜ[A] (φ.inv ≫ composeThrough r Y X t) = t := fun t => by
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, Preadditive.comp_add, TensorProduct.tmul_add, hx, hy]
    | tmul a f =>
      have h : φ.inv ≫ a ≫ f = r.symm (φ.inv ≫ a) • f :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ f) (r.apply_symm_apply _).symm)
      have h' : r.symm (φ.inv ≫ a) • φ.hom = a :=
        (congrArg (φ.hom ≫ ·) (r.apply_symm_apply _)).trans (φ.hom_inv_id_assoc a)
      change φ.hom ⊗ₜ[A] (φ.inv ≫ a ≫ f) = _
      rw [h, ← TensorProduct.smul_tmul, h']
  refine ⟨fun s t h => ?_, fun g => ⟨φ.hom ⊗ₜ[A] (φ.inv ≫ g), φ.hom_inv_id_assoc g⟩⟩
  rw [← key s, ← key t, h]

/-- Composition through `e` is bijective if there are no morphisms. -/
theorem bijective_composeThrough_of_eq_zero (h : ∀ a : Y ⟶ e, a = 0) (h' : ∀ x : Y ⟶ X, x = 0) :
    Function.Bijective (composeThrough r Y X) := by
  let := moduleInto r Y
  let := moduleFrom r X
  have : Subsingleton (Y ⟶ e) := ⟨fun a b => (h a).trans (h b).symm⟩
  exact ⟨fun s t _ => Subsingleton.elim s t, fun x => ⟨0, (map_zero _).trans (h' x).symm⟩⟩

end Vanishing

end Discrete

open DerivedCategory

variable {R : Type w} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{w} R)]

/-- A ring has no extensions with other modules, in degrees other than zero. -/
theorem eq_zero_of_singleFunctor {i j : ℤ} (h : i ≠ j) {P : ModuleCat.{w} R}
    (f : (singleFunctor (ModuleCat.{w} R) i).obj (ModuleCat.of R R) ⟶
      (singleFunctor (ModuleCat.{w} R) j).obj P) : f = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact TStructure.t.zero f i j h
  · exact from_singleFunctor_obj_eq_zero_of_projective
      (L := (CochainComplex.singleFunctor (ModuleCat.{w} R) j).obj P) f j h

/-- **The classical projective modules of rank `n` are the examples over a discrete ring `R`**: in
the derived category of `R` they are projective of rank `n`. -/
theorem isProjectiveOfRankOver_singleFunctor (n : ℕ) {P : ModuleCat.{w} R}
    (hP : Module.IsProjectiveOfRank n R P) :
    IsProjectiveOfRankOver ((singleFunctor (ModuleCat.{w} R) 0).obj (ModuleCat.of R R)) n
      ((singleFunctor (ModuleCat.{w} R) 0).obj P) := by
  let r := multiplications (singleFunctor (ModuleCat.{w} R) 0)
  refine ⟨R, ‹_›, r, ?_, fun i => ?_⟩
  · let := moduleFrom r ((singleFunctor (ModuleCat.{w} R) 0).obj P)
    obtain ⟨_, _, h⟩ := hP
    have a := elementsEquiv (singleFunctor (ModuleCat.{w} R) 0) P
    exact ⟨Module.Projective.of_equiv a, Module.Finite.equiv a, fun p =>
      (congrFun (Module.rankAtStalk_eq_of_equiv a.symm) p).trans (h p)⟩
  · obtain rfl | hi := eq_or_ne i 0
    · exact bijective_composeThrough_of_iso r ((shiftFunctorZero _ ℤ).app _)
    · have φ := ((singleFunctors (ModuleCat.{w} R)).shiftIso i (-i) 0 (by lia)).app
        (ModuleCat.of R R)
      have h : ∀ {Q : ModuleCat.{w} R} (f : ((singleFunctor (ModuleCat.{w} R) 0).obj
          (ModuleCat.of R R))⟦i⟧ ⟶ (singleFunctor (ModuleCat.{w} R) 0).obj Q), f = 0 := fun f => by
        rw [← cancel_epi φ.inv, comp_zero]
        exact eq_zero_of_singleFunctor (by lia) _
      exact bijective_composeThrough_of_eq_zero r h h

section Classifying

open AlgebraicGeometry InfinityCat SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {n : ℕ} [InnerFibration q]

/-- `BGL_n` is unique, up to natural equivalence. -/
theorem classifyingStackGL_unique (X Y : ClassifyingStackGL q n) :
    AreNaturallyEquivalent X.toFun Y.toFun :=
  have := quasicategory_commutativeAlgebras (q := q)
  have : Quasicategory (connectiveEInfinityRings q : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  FurtherNotions.MappingSpectrum.areNaturallyEquivalent_of_isClassifiedBySpaces X.isClassified
    Y.isClassified

omit [InnerFibration q] in
/-- The pairs of an algebra and a module are the modules over the object `⟨1⟩`. -/
theorem isPullback_toAlgebras : IsPullback
    (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι (algebrasWithModule.toAlgebras q)
    (commutativeModules.proj q) (lift (𝟙 _) (SSet.const (NFin.pt 1))) := by
  have w : (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι ≫ commutativeModules.proj q =
      algebrasWithModule.toAlgebras q ≫ lift (𝟙 _) (SSet.const (NFin.pt 1)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [commutativeModules.proj])
      (by simp [commutativeModules.proj, fibre_ι_comp])
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift s.fst
    (range_le_fibre _ _ _ ?_)) (fun s => Subcomplex.lift_ι _ _) (fun s => ?_) fun s m h _ => ?_⟩⟩
  · have := s.condition =≫ snd _ _
    simpa [commutativeModules.proj] using this
  · have := s.condition =≫ fst _ _
    simpa [commutativeModules.proj, algebrasWithModule.toAlgebras] using this
  · exact (cancel_mono (Subcomplex.ι _)).1 (h.trans (Subcomplex.lift_ι _ _).symm)

/-- The projection from the pairs of an algebra and a module is an inner fibration. -/
theorem innerFibration_toAlgebras : InnerFibration (algebrasWithModule.toAlgebras q) :=
  (innerFibration_iff _).2 (MorphismProperty.of_isPullback isPullback_toAlgebras
    (commutativeModules.innerFibration_proj q).mem)

/-- A projective module of rank `n` over `A` is a point of `BGL_n(A)`. -/
theorem nonempty_edge_of_isProjectiveModuleOfRank (X : ClassifyingStackGL q n)
    (A : (connectiveEInfinityRings q : SSet.{u + 1}) _⦋0⦌)
    {M : (underlying (commutativeModulesOver.proj q A.1) : SSet.{u + 1}) _⦋0⦌}
    (hM : IsProjectiveModuleOfRank q A.1 n M) :
    Nonempty (Edge kanComplexNerve.point (X.toFun.app _ A)) := by
  have hi := innerFibration_toAlgebras (q := q)
  have := quasicategory_commutativeAlgebras (q := q)
  have hx : M.1.1 ∈ (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((vertex_mem_fibre_iff _ _ _).1 M.2)
  let x : (algebrasWithModule q) _⦋0⦌ := ⟨M.1.1, hx⟩
  have hxA : (algebrasWithModule.toAlgebras q).app _ x = A.1 :=
    (vertex_mem_fibre_iff _ _ _).1 M.1.2
  have hxP : x ∈ (projectiveBaseChanges q n).obj (op ⦋0⦌) := fun e => by
    have he : (algebrasWithModule q).map e.op x = (algebrasWithModule q).σ 0 x := by
      rw [Subsingleton.elim e (SimplexCategory.σ 0)]
      rfl
    rw [he]
    refine ⟨isCoCartesianEdge_degenerate x, fun i => ⟨A.1, M, hM, ?_⟩⟩
    fin_cases i
    · exact (congrArg Subtype.val ((algebrasWithModule q).δ_comp_σ_self_apply (i := 0) x)).symm
    · exact (congrArg Subtype.val ((algebrasWithModule q).δ_comp_σ_succ_apply (i := 0) x)).symm
  let y : (projectiveBaseChanges q n : SSet.{u + 1}) _⦋0⦌ := ⟨x, hxP⟩
  have hy : (SSet.const A : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ (connectiveEInfinityRings q).ι =
      SSet.const y ≫ (projectiveBaseChanges q n).ι ≫ algebrasWithModule.toAlgebras q :=
    (SSet.const_comp A _).trans ((congrArg SSet.const hxA.symm).trans (SSet.const_comp y
      ((projectiveBaseChanges q n).ι ≫ algebrasWithModule.toAlgebras q)).symm)
  let z := pullback.lift _ _ hy
  obtain ⟨-, χ, hχ⟩ := X.isClassified
  obtain ⟨e⟩ := SatakeTheory.ClassifiedFibration.exists_iso_fibre X.toFun A
  exact ⟨mapSpace.edge (pullback.lift (z ≫ χ) (𝟙 _) (by
    rw [Category.assoc, hχ.1, pullback.lift_fst, Category.id_comp]) ≫ e.hom)⟩

end Classifying

end

end ComplementaryLemmas
