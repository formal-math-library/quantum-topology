import Canon.Export.LinkHom.CobordismOver
import Canon.BarNatan.Cob3.Sanity

/-!
# Tests for undotted cobordisms over a ring

* The objects are the smoothings and every morphism is an `R`-linear combination of cobordisms.
* The relations `S`, `T` and `4Tu` hold. Hence necks can be cut, and twice a closed surface of
  genus two is zero.
* The relations do not collapse the category: a multiple of the identity of the empty smoothing is
  zero only for the coefficient zero, so that over a ring of characteristic two a torus is zero and
  the identity is not.
* Over the integers the category is `Cob3l`.
-/

namespace Export.CobordismOverSanity

open CategoryTheory BarNatan

variable {k : ℕ} (R : Type) [CommRing R]

/-- A smoothing as an object over `R`. -/
noncomputable def obj (O : Smoothing k) : Cob3lOver R k :=
  (cobClassOver R k).obj (Cob3.of O)

/-- A cobordism as a morphism over `R`. -/
noncomputable def cls {O O' : Smoothing k} (C : Cobordism O O') : obj R O ⟶ obj R O' :=
  (cobClassOver R k).map (Cob3.homMk C)

/-- The objects are the smoothings. -/
theorem obj_bijective : Function.Bijective (obj R : Smoothing k → Cob3lOver R k) :=
  ⟨fun _ _ h => congrArg (fun X : Cob3lOver R k => Cob3.smoothing X.as) h,
    fun X => ⟨Cob3.smoothing X.as, rfl⟩⟩

/-- Composition places cobordisms atop one another, and identities are product cobordisms. -/
theorem cls_comp {O O' O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'') :
    cls R C ≫ cls R C' = cls R (C.comp C') ∧ cls R (Cobordism.id O) = 𝟙 (obj R O) :=
  ⟨((cobClassOver R k).map_comp _ _).symm.trans
      (congrArg (cobClassOver R k).map (Cob3.homMk_comp C C')),
    (congrArg (cobClassOver R k).map (Cob3.homMk_id O)).trans ((cobClassOver R k).map_id _)⟩

/-- Every morphism is a combination of cobordisms with coefficients in `R`. -/
theorem exists_eq_sum {O O' : Smoothing k} (f : obj R O ⟶ obj R O') :
    ∃ s : Cobordism O O' →₀ R, f = s.sum fun C r => r • cls R C := by
  let F := CategoryTheory.Quotient.functor (localRelOver R k)
  have : F.Linear R := Quotient.linear_functor R _ (localRelOver_smul R k)
  obtain ⟨g, rfl⟩ := F.map_surjective f
  refine Finsupp.induction_linear (motive := fun g : Cobordism O O' →₀ R =>
    ∃ s : Cobordism O O' →₀ R, F.map (X := (Free.embedding R (Cob3 k)).obj (Cob3.of O))
      (Y := (Free.embedding R (Cob3 k)).obj (Cob3.of O')) g = s.sum fun C r => r • cls R C)
    g ?_ ?_ ?_
  · exact ⟨0, (F.map_zero _ _).trans Finsupp.sum_zero_index.symm⟩
  · rintro g₁ g₂ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    refine ⟨s₁ + s₂, ?_⟩
    rw [Finsupp.sum_add_index' (h := fun C r => r • cls R C) (fun _ => zero_smul R _)
      (fun _ _ _ => add_smul _ _ _), ← h₁, ← h₂]
    exact F.map_add
  · intro C r
    refine ⟨Finsupp.single C r, Eq.trans ?_ (Finsupp.sum_single_index
      (h := fun C r => r • cls R C) (zero_smul R _)).symm⟩
    exact (congrArg F.map (single_eq_smul_map R (Cob3.homMk C) r)).trans (F.map_smul r _)

/-- A relation of the integers holds over `R`. -/
theorem map_eq_zero {O O' : Smoothing k} {y : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (hy : y ∈ localGen O O') :
    (Cob3.changeCoeff R k ⋙ CategoryTheory.Quotient.functor (localRelOver R k)).map y = 0 :=
  (CategoryTheory.Quotient.sound _ (idealRelLin_of_mem R (localGenOver R k)
      (x := (Cob3.changeCoeff R k).map y) ⟨O, O', y, rfl, rfl, hy,
        ((Category.id_comp _).trans (Category.comp_id _)).symm⟩)).trans
    ((CategoryTheory.Quotient.functor (localRelOver R k)).map_zero _ _)

/-- The class over `R` of an integral cobordism is its class. -/
theorem map_freeMk {O O' : Smoothing k} (C : Cobordism O O') :
    (Cob3.changeCoeff R k ⋙ CategoryTheory.Quotient.functor (localRelOver R k)).map
      (Cob3.freeMk C) = cls R C :=
  congrArg (CategoryTheory.Quotient.functor (localRelOver R k)).map
    (Cob3.changeCoeff_map_freeMk C)

/-- The relation `S`. -/
theorem sphere {O O' : Smoothing k} (C : Cobordism O O') (h : 0 ∈ C.closed) : cls R C = 0 :=
  (map_freeMk R C).symm.trans (map_eq_zero R (Or.inl ⟨C, h, rfl⟩))

/-- The relation `T`. -/
theorem torus {O O' : Smoothing k} (C : Cobordism O O') :
    cls R (C.addClosed 1) = cls R C + cls R C := by
  have h := map_eq_zero R (k := k) (O := O) (O' := O') (Or.inr (Or.inl ⟨C, rfl⟩))
  rw [Functor.map_sub, Functor.map_add, map_freeMk, map_freeMk] at h
  exact sub_eq_zero.1 (show cls R (C.addClosed 1) - (cls R C + cls R C) = 0 from h)

/-- The relation `4Tu`. -/
theorem fourTu {O O' : Smoothing k} (D : Cobordism (O.addLoops 4) O') :
    cls R ((Cobordism.tube O 0 1).comp D) + cls R ((Cobordism.tube O 2 3).comp D) =
      cls R ((Cobordism.tube O 0 2).comp D) + cls R ((Cobordism.tube O 1 3).comp D) := by
  have h := map_eq_zero R (k := k) (O := O) (O' := O') (Or.inr (Or.inr ⟨D, rfl⟩))
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul, Functor.map_add, Functor.map_neg, map_freeMk] at h
  have h' : cls R ((Cobordism.tube O 0 1).comp D) +
      (cls R ((Cobordism.tube O 2 3).comp D) +
        (-cls R ((Cobordism.tube O 0 2).comp D) + -cls R ((Cobordism.tube O 1 3).comp D))) = 0 := h
  rw [← sub_eq_zero, ← h']
  abel

/-- Two closed tori multiply a cobordism by four. -/
theorem torus_torus {O O' : Smoothing k} (C : Cobordism O O') :
    cls R ((C.addClosed 1).addClosed 1) = (4 : R) • cls R C := by
  rw [torus, torus]
  simp only [← two_smul R, smul_smul]
  norm_num

/-- **Neck cutting.** Twice a tube is the sum of the two ways of cutting it into two disks and
adding a handle to one of them. -/
theorem neck_cutting : (2 : R) • cls R (Cob3Sanity.annulus 0) =
    cls R (Cob3Sanity.twoDisks 1 0) + cls R (Cob3Sanity.twoDisks 0 1) := by
  have h := fourTu R (Cob3Sanity.twoPants 0)
  have h01 : (Cobordism.tube (Cob3Sanity.loops 0) 0 1).comp (Cob3Sanity.twoPants 0) =
    Cob3Sanity.twoDisks 1 0 := by decide
  have h23 : (Cobordism.tube (Cob3Sanity.loops 0) 2 3).comp (Cob3Sanity.twoPants 0) =
    Cob3Sanity.twoDisks 0 1 := by decide
  have h02 : (Cobordism.tube (Cob3Sanity.loops 0) 0 2).comp (Cob3Sanity.twoPants 0) =
    Cob3Sanity.annulus 0 := by decide
  have h13 : (Cobordism.tube (Cob3Sanity.loops 0) 1 3).comp (Cob3Sanity.twoPants 0) =
    Cob3Sanity.annulus 0 := by decide
  rw [h01, h23, h02, h13] at h
  rw [two_smul]
  exact h.symm

/-- Twice a closed surface of genus two is zero. -/
theorem two_smul_genus_two : (2 : R) • cls R (Cob3Sanity.closedSurface 2) = 0 := by
  have h := congrArg (· ≫ cls R Cob3Sanity.twoCaps) (neck_cutting R)
  simp only [Linear.smul_comp, Preadditive.add_comp, (cls_comp R _ _).1] at h
  have h0 : (Cob3Sanity.annulus 0).comp Cob3Sanity.twoCaps = Cob3Sanity.closedSurface 2 := by
    decide
  have h1 : (Cob3Sanity.twoDisks 1 0).comp Cob3Sanity.twoCaps =
    (Cob3Sanity.closedSurface 2).addClosed 1 := by decide
  have h2 : (Cob3Sanity.twoDisks 0 1).comp Cob3Sanity.twoCaps =
    (Cob3Sanity.closedSurface 2).addClosed 1 := by decide
  rw [h0, h1, h2, torus, two_smul] at h
  rw [two_smul]
  exact add_eq_left.1 h.symm

/-- Khovanov's matrices respect the relations over `R`. -/
theorem khovanov_eq_of_rel {O O' : Smoothing 0}
    (f g : (Free.embedding R (Cob3 0)).obj (Cob3.of O) ⟶
      (Free.embedding R (Cob3 0)).obj (Cob3.of O'))
    (h : localRelOver R 0 f g) :
    Cob3.khovanovMatrixOver R O O' f = Cob3.khovanovMatrixOver R O O' g := by
  rw [← sub_eq_zero, ← map_sub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => Cob3.khovanovMatrixOver R O O' y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨X', Y', a, x, b, ⟨P, P', z, hX, hY, hz, rfl⟩, rfl⟩
    cases hX
    cases hY
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine (Cob3.khovanovMatrixOver_comp (O' := P) a _).trans ?_
    refine Eq.trans (congrArg _ (Cob3.khovanovMatrixOver_comp (O := P) (O' := P') _ b)) ?_
    refine (congrArg (fun M => _ * (M * _))
      (Cob3.khovanovMatrixOver_eq_zero_of_mem_localGen hz)).trans ?_
    exact (congrArg _ (Matrix.zero_mul _)).trans (Matrix.mul_zero _)
  · exact map_zero _
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [map_neg, hy, neg_zero]

/-- A multiple of the identity of the empty smoothing vanishes only for the coefficient zero:
the relations do not collapse the category. -/
theorem smul_id_eq_zero_iff (r : R) :
    r • 𝟙 (obj R (Cob3Sanity.loops 0)) = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  let O := Cob3Sanity.loops 0
  let F := CategoryTheory.Quotient.functor (localRelOver R 0)
  have : F.Linear R := Quotient.linear_functor R _ (localRelOver_smul R 0)
  have h1 : F.map (r • 𝟙 ((Free.embedding R (Cob3 0)).obj (Cob3.of O))) = F.map 0 := by
    rw [F.map_smul, F.map_id, F.map_zero]
    exact h
  have h2 := khovanov_eq_of_rel R _ _ ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h1)
  rw [Cob3.khovanovMatrixOver_smul, Cob3.khovanovMatrixOver_id, map_zero] at h2
  simpa using congrFun (congrFun h2 ∅) ∅

/-- Over a ring in which two is zero a closed torus is zero while the identity is not. -/
theorem torus_char_two :
    cls (ZMod 2) ((Cobordism.id (Cob3Sanity.loops 0)).addClosed 1) = 0 ∧
      𝟙 (obj (ZMod 2) (Cob3Sanity.loops 0)) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [torus, (cls_comp (ZMod 2) (Cobordism.id _) (Cobordism.id _)).2, ← two_smul (ZMod 2),
      show (2 : ZMod 2) = 0 from rfl, zero_smul]
  · exact absurd ((smul_id_eq_zero_iff (ZMod 2) 1).1 (by rw [one_smul]; exact h)) (by decide)

/-- Over the integers the change of coefficients does nothing. -/
theorem changeCoeff_int_map {X Y : Free ℤ (Cob3 k)} (f : X ⟶ Y) :
    (Cob3.changeCoeff ℤ k).map f = f := by
  refine Finsupp.induction_linear
    (motive := fun f : ((show Cob3 k from X) ⟶ (show Cob3 k from Y)) →₀ ℤ =>
      (Cob3.changeCoeff ℤ k).map (X := X) (Y := Y) f = f) f ?_ ?_ ?_
  · exact (Cob3.changeCoeff ℤ k).map_zero _ _
  · intro g g' hg hg'
    exact (Cob3.changeCoeff ℤ k).map_add.trans (congrArg₂ (· + ·) hg hg')
  · intro C n
    exact (Free.lift_map_single ℤ (Free.embedding ℤ (Cob3 k)) C n).trans
      (Finsupp.smul_single_one C n)

/-- Over the integers the relations are those of `Cob3l`. -/
theorem rel_int_iff {X Y : Free ℤ (Cob3 k)} (f g : X ⟶ Y) :
    localRelOver ℤ k f g ↔ localRel k f g := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [localRelOver, idealRelLin] at h
    refine AddSubgroup.closure_mono ?_ h
    rintro y ⟨X', Y', a, x, b, ⟨P, P', z, hX, hY, hz, rfl⟩, rfl⟩
    cases hX
    cases hY
    exact ⟨P, P', a, z, b, hz, congrArg (fun u => a ≫ u ≫ b)
      ((Category.id_comp _).trans ((Category.comp_id _).trans (changeCoeff_int_map z)))⟩
  · simp only [localRel] at h
    refine AddSubgroup.closure_mono ?_ h
    rintro y ⟨P, P', a, z, b, hz, rfl⟩
    exact ⟨_, _, a, (Cob3.changeCoeff ℤ k).map z, b,
      ⟨P, P', z, rfl, rfl, hz, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩,
      congrArg (fun u => a ≫ u ≫ b) (changeCoeff_int_map z).symm⟩

/-- Reading an integral class as a class over the integers. -/
noncomputable def ofInt (k : ℕ) : Cob3l k ⥤ Cob3lOver ℤ k :=
  CategoryTheory.Quotient.lift (localRel k)
    (Cob3.changeCoeff ℤ k ⋙ CategoryTheory.Quotient.functor (localRelOver ℤ k))
    fun _ _ f g h => CategoryTheory.Quotient.sound _
      (by rw [changeCoeff_int_map f, changeCoeff_int_map g]; exact (rel_int_iff f g).2 h)

/-- Over the integers the category is `Cob3l`: reading integral classes over the integers sends
the class of a cobordism to its class, and is bijective on objects and on morphisms. -/
theorem ofInt_isomorphism :
    (∀ {O O' : Smoothing k} (C : Cobordism O O'),
      (ofInt k).map (Cob3l.homMk C) = cls ℤ C) ∧
    Function.Bijective ((ofInt k).obj : Cob3l k → Cob3lOver ℤ k) ∧
    ∀ X Y : Cob3l k, Function.Bijective
      ((ofInt k).map : (X ⟶ Y) → ((ofInt k).obj X ⟶ (ofInt k).obj Y)) := by
  refine ⟨fun C => map_freeMk ℤ C, ⟨fun X Y h => ?_, fun X => ⟨⟨X.as⟩, rfl⟩⟩,
    fun X Y => ⟨fun a b hab => ?_, fun c => ?_⟩⟩
  · exact congrArg (fun Z : Cob3lOver ℤ k => (⟨Z.as⟩ : Cob3l k)) h
  · obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (localRel k)).map_surjective
      (X := X.as) (Y := Y.as) a
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (localRel k)).map_surjective
      (X := X.as) (Y := Y.as) b
    refine CategoryTheory.Quotient.sound _ ((rel_int_iff f g).1 ?_)
    have h := (CategoryTheory.Quotient.functor_map_eq_iff (localRelOver ℤ k)
      ((Cob3.changeCoeff ℤ k).map f) ((Cob3.changeCoeff ℤ k).map g)).1 hab
    rwa [changeCoeff_int_map f, changeCoeff_int_map g] at h
  · obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (localRelOver ℤ k)).map_surjective
      (X := X.as) (Y := Y.as) c
    exact ⟨(CategoryTheory.Quotient.functor (localRel k)).map f,
      congrArg (CategoryTheory.Quotient.functor (localRelOver ℤ k)).map (changeCoeff_int_map f)⟩

end Export.CobordismOverSanity
