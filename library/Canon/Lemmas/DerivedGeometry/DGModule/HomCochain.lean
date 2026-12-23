import Canon.Lemmas.DerivedGeometry.DGModule.DegreeCochain

/-!
# Maps of dg modules and cochains between complexes

Over an algebra in degree zero a dg module is a complex of modules.  The maps of degree `n` between
two of them are the cochains of degree `-n` between the complexes in the sense of Mathlib, and
their differential is that of the complex of cochains.  So the cycles and the boundaries are the
cocycles and the coboundaries there.

## Main definitions and results

* `DerivedGeometry.DGModule.cochainEquiv M N n`: maps of degree `n` are cochains of degree `-n`;
* `DerivedGeometry.DGModule.δ_cochainEquiv`: the differentials agree;
* `DerivedGeometry.DGModule.mem_homCycles_iff_δ_eq_zero`,
  `DerivedGeometry.DGModule.mem_homBoundaries_iff_exists_δ_eq`: so do cycles and boundaries.
-/

universe u

open CategoryTheory DirectSum CochainComplex.HomComplex

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  (M N : DGModule (CommDGAlgCat.ofAlgebra k A).obj)

attribute [local instance] degreeZeroModule

/-- A map of degree `n` of dg modules over an algebra in degree zero is linear. -/
theorem gradedHom_smul {n : ℤ} (f : gradedHom M N n) (a : A) (x : M.carrier) :
    f.1 (a • x) = a • f.1 x := by
  refine (f.2.2 (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) a) x).trans ?_
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]

/-- The cochain of degree `-n` of a map of degree `n`. -/
noncomputable def gradedHomCochain (n : ℤ) :
    gradedHom M N n →+ Cochain (degreeCochain M) (degreeCochain N) (-n) where
  toFun f := Cochain.mk fun p q h => ModuleCat.ofHom
    { toFun := fun x => cochainMk N q (f.1 (cochainVal M x)) (by
        rw [← h, neg_add, neg_neg]
        exact f.2.1 (cochainVal_mem M x))
      map_add' := fun x y => Subtype.ext (map_add f.1 _ _)
      map_smul' := fun a x => Subtype.ext (gradedHom_smul M N f a _) }
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A map is determined by its cochain. -/
theorem gradedHomCochain_injective (n : ℤ) : Function.Injective (gradedHomCochain M N n) := by
  intro f g e
  refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
  refine M.induction_on (C := fun x => f.1 x = g.1 x) x (by simp) (fun m y hy => ?_)
    fun y z ey ez => by rw [map_add, map_add, ey, ez]
  have hy' : y ∈ M.deg (- -m) := by rwa [neg_neg]
  exact congrArg (fun c => cochainVal N (c.v (-m) _ rfl (cochainMk M (-m) y hy'))) e

/-- Every cochain comes from a map. -/
theorem gradedHomCochain_surjective (n : ℤ) : Function.Surjective (gradedHomCochain M N n) := by
  intro c
  let _ := M.isInternal.chooseDecomposition
  have hdeg {m : ℤ} {x : M.carrier} (hx : x ∈ M.deg m) : x ∈ M.deg (- -m) := by rwa [neg_neg]
  let piece (m : ℤ) : M.deg m →+ N.carrier :=
    AddMonoidHom.mk' (fun x => cochainVal N (c.v (-m) (-m + -n) rfl
      (cochainMk M (-m) x.1 (hdeg x.2)))) fun x y => congrArg (cochainVal N)
        (map_add (c.v (-m) (-m + -n) rfl).hom (cochainMk M (-m) x.1 (hdeg x.2))
          (cochainMk M (-m) y.1 (hdeg y.2)))
  let F : M.carrier →+ N.carrier :=
    (DirectSum.toAddMonoid piece).comp (decomposeAddEquiv M.deg).toAddMonoidHom
  have hF : ∀ {p q : ℤ} (h : p + -n = q) (x : (degreeCochain M).X p),
      F (cochainVal M x) = cochainVal N (c.v p q h x) := by
    rintro p q h x
    obtain ⟨m, rfl⟩ : ∃ m, p = -m := ⟨-p, by ring⟩
    subst h
    have hx : cochainVal M x ∈ M.deg m := by simpa using cochainVal_mem M x
    show DirectSum.toAddMonoid piece (decompose M.deg (cochainVal M x)) = _
    rw [decompose_of_mem M.deg hx, DirectSum.toAddMonoid_of]
    rfl
  have hmem : ∀ {m : ℤ} {x : M.carrier}, x ∈ M.deg m → F x ∈ N.deg (m + n) := fun {m x} hx => by
    have h := cochainVal_mem N (c.v (-m) (-m + -n) rfl (cochainMk M (-m) x (hdeg hx)))
    rw [← hF rfl, neg_add, neg_neg, neg_neg] at h
    exact h
  have hsmul : ∀ (a : A) (x : M.carrier), F (a • x) = a • F x := fun a x => by
    refine M.induction_on (C := fun x => F (a • x) = a • F x) x (by simp) (fun m y hy => ?_)
      fun y z ey ez => by rw [smul_add, map_add, map_add, smul_add, ey, ez]
    refine (hF rfl (a • cochainMk M (-m) y (hdeg hy))).trans ?_
    rw [map_smul]
    exact congrArg (a • ·) (hF rfl (cochainMk M (-m) y (hdeg hy))).symm
  refine ⟨⟨F, hmem, fun {e a} ha x => ?_⟩, ?_⟩
  · by_cases he : e = 0
    · subst he
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      exact hsmul a x
    · obtain rfl : a = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg he ha
      simp
  · ext p q h x
    exact cochainVal_injective N _ (hF h x)

/-- The maps of degree `n` between two dg modules over an algebra in degree zero are the cochains
of degree `-n` between their complexes. -/
noncomputable def cochainEquiv (n : ℤ) :
    gradedHom M N n ≃+ Cochain (degreeCochain M) (degreeCochain N) (-n) :=
  AddEquiv.ofBijective (gradedHomCochain M N n)
    ⟨gradedHomCochain_injective M N n, gradedHomCochain_surjective M N n⟩

/-- The differential of a map of degree `n` is that of its cochain. -/
theorem δ_cochainEquiv {m n : ℤ} (hm : m + 1 = n) (f : gradedHom M N n) :
    δ (-n) (-m) (cochainEquiv M N n f) = cochainEquiv M N m ⟨homD M N n f.1, by
      rw [eq_sub_of_add_eq hm]
      exact homD_mem M N f.2⟩ := by
  obtain rfl := eq_sub_of_add_eq hm
  ext p q h x
  refine cochainVal_injective N _ ?_
  rw [δ_v (-n) (-(n - 1)) (by ring) _ p q h (q - 1) (p + 1) rfl rfl]
  change cochainVal N (((degreeCochain N).d (q - 1) q).hom _) + ((-(n - 1)).negOnePow : ℤ) •
      f.1 (cochainVal M (((degreeCochain M).d p (p + 1)).hom x)) =
    N.d (f.1 (cochainVal M x)) - (n.negOnePow : ℤ) • f.1 (M.d (cochainVal M x))
  rw [cochainVal_d N (q - 1) q (by ring), cochainVal_d M p _ rfl, Int.negOnePow_neg,
    Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg, neg_smul,
    ← sub_eq_add_neg]
  rfl

variable {M N}

/-- A map of degree `n` is a cycle exactly when its cochain is a cocycle. -/
theorem mem_homCycles_iff_δ_eq_zero {n : ℤ} (f : gradedHom M N n) :
    f.1 ∈ homCycles M N n ↔ δ (-n) (-(n - 1)) (cochainEquiv M N n f) = 0 := by
  rw [δ_cochainEquiv M N (sub_add_cancel n 1), EmbeddingLike.map_eq_zero_iff]
  exact ⟨fun h => Subtype.ext h.2, fun h => ⟨f.2, congrArg Subtype.val h⟩⟩

/-- A map of degree `n` is a boundary exactly when its cochain is a coboundary. -/
theorem mem_homBoundaries_iff_exists_δ_eq {n : ℤ} (f : gradedHom M N n) :
    f.1 ∈ homBoundaries M N n ↔ ∃ c, δ (-(n + 1)) (-n) c = cochainEquiv M N n f := by
  have key (g : gradedHom M N (n + 1)) : δ (-(n + 1)) (-n) (cochainEquiv M N (n + 1) g) =
      cochainEquiv M N n f ↔ homD M N (n + 1) g.1 = f.1 := by
    rw [δ_cochainEquiv M N rfl, EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff]
  exact ⟨fun ⟨g, hg, h⟩ => ⟨_, (key ⟨g, hg⟩).2 h⟩, fun ⟨c, hc⟩ => by
    obtain ⟨g, rfl⟩ := (cochainEquiv M N (n + 1)).surjective c
    exact ⟨g.1, g.2, (key g).1 hc⟩⟩

end DerivedGeometry.DGModule
