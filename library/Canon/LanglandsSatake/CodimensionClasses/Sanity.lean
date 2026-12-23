import Canon.LanglandsSatake.CodimensionClasses
import Canon.ClassicalLanglands.DModule.Dimension.Sanity
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExtendFromPart
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImage
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.DirectImageClasses
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.TwoParts

/-!
# Tests of the classes graded by codimension

The parts of different codimensions are disjoint.  Along the identity everything has codimension
zero, and then the classes are those of degree zero alone, which are arbitrary.  The structure map
of the affine line has codimension one, and zero after shifting down by one.  Along the map of the
union of a point and a line to the point the classes of degree zero live on the point alone.  Along
a smooth map the families are the maps to the de Rham direct image, as the definition is meant.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  TopologicalSpace

namespace LanglandsSatake.CodimensionClassesTests

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]

omit [Smooth X.hom] [Smooth Y.hom] in
/-- The parts of different codimensions are disjoint. -/
theorem codimensionLocus_disjoint (f : X ⟶ Y) (δ : ℕ) {n m : ℕ} (h : n ≠ m) :
    codimensionLocus f δ n ⊓ codimensionLocus f δ m = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hn, hm⟩ => ?_
  obtain ⟨p, hp, hxp⟩ : ∃ p : ℕ × ℕ, p.1 = p.2 + (δ + n) ∧ x ∈ dimensionPairLocus f p := by
    simpa [codimensionLocus, Opens.mem_iSup] using hn
  obtain ⟨q, hq, hxq⟩ : ∃ q : ℕ × ℕ, q.1 = q.2 + (δ + m) ∧ x ∈ dimensionPairLocus f q := by
    simpa [codimensionLocus, Opens.mem_iSup] using hm
  have hpq : p ≠ q := fun e => h (by subst e; omega)
  exact (pairwise_disjoint_dimensionPairLocus f hpq).le
    (show x ∈ dimensionPairLocus f p ⊓ dimensionPairLocus f q from ⟨hxp, hxq⟩)

omit [Smooth Y.hom] in
/-- The identity has codimension zero everywhere. -/
theorem codimensionLocus_id_zero : codimensionLocus (𝟙 X) 0 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨n, hn⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (trivial : x ∈ (⊤ : X.left.Opens)))
  exact Opens.mem_iSup.2 ⟨(n, n), Opens.mem_iSup.2 ⟨rfl, hn, hn⟩⟩

omit [Smooth Y.hom] in
/-- The identity has no part of positive codimension. -/
theorem codimensionLocus_id_pos {δ n : ℕ} (h : 0 < δ + n) :
    codimensionLocus (𝟙 X) δ n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨p, hp, hx₁, hx₂⟩ : ∃ p : ℕ × ℕ, p.1 = p.2 + (δ + n) ∧ x ∈ dimensionPairLocus (𝟙 X) p := by
    simpa [codimensionLocus, Opens.mem_iSup] using hx
  exact absurd (dimensionLocus_unique hx₁ hx₂) (by omega)

omit [Smooth Y.hom] in
/-- Along the identity the classes of positive degree vanish. -/
theorem classes_id_pos {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {x : ∀ n, Abelian.Ext ((transferBimodule (𝟙 X)).sheafTensorOnSheaves.obj M) N n}
    (hx : x ∈ codimensionClasses (𝟙 X) 0 M N) {n : ℕ} (hn : n ≠ 0) : x n = 0 := by
  obtain ⟨z, hz⟩ := hx n
  have h0 : IsZero ((extendFromOpen (codimensionLocus (𝟙 X) 0 n)
      (differentialOperatorSheaf X)).obj
        ((transferBimodule (𝟙 X)).sheafTensorOnSheaves.obj M)) := by
    rw [codimensionLocus_id_pos (by omega)]
    exact isZero_extendFromOpen_bot _
  rw [← hz, h0.eq_of_tgt ((extendFromOpenUnit _ _).app _) 0, Abelian.Ext.mk₀_zero,
    Abelian.Ext.zero_comp]

omit [Smooth Y.hom] in
/-- Along the identity every class of degree zero occurs. -/
theorem classes_id_zero {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (e : Abelian.Ext ((transferBimodule (𝟙 X)).sheafTensorOnSheaves.obj M) N 0) :
    ∃ x ∈ codimensionClasses (𝟙 X) 0 M N, x 0 = e := by
  refine ⟨Function.update 0 0 e, fun n => ?_, Function.update_self ..⟩
  by_cases hn : n = 0
  · subst hn
    let N₀ := (transferBimodule (𝟙 X)).sheafTensorOnSheaves.obj M
    let η := (extendFromOpenUnit (codimensionLocus (𝟙 X) 0 0)
      (differentialOperatorSheaf X)).app N₀
    have hη : IsIso η := by
      change IsIso ((extendFromOpenUnit (codimensionLocus (𝟙 X) 0 0)
        (differentialOperatorSheaf X)).app N₀)
      rw [codimensionLocus_id_zero]
      exact isIso_extendFromOpenUnit_top _ _
    refine ⟨(Abelian.Ext.mk₀ (@inv _ _ _ _ η hη)).comp e (zero_add 0), ?_⟩
    refine (Abelian.Ext.mk₀_comp_mk₀_assoc η _ e).trans ?_
    rw [IsIso.hom_inv_id]
    exact (Abelian.Ext.mk₀_id_comp e).trans (Function.update_self 0 e 0).symm
  · exact ⟨0, by rw [Abelian.Ext.comp_zero, Function.update_of_ne hn]; rfl⟩

omit [Smooth Y.hom] in
/-- Along the identity shifted down there are no classes. -/
theorem classes_id_shift {δ : ℕ} (hδ : δ ≠ 0)
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {x : ∀ n, Abelian.Ext ((transferBimodule (𝟙 X)).sheafTensorOnSheaves.obj M) N n}
    (hx : x ∈ codimensionClasses (𝟙 X) δ M N) (n : ℕ) : x n = 0 := by
  obtain ⟨z, hz⟩ := hx n
  have h0 : IsZero ((extendFromOpen (codimensionLocus (𝟙 X) δ n)
      (differentialOperatorSheaf X)).obj
        ((transferBimodule (𝟙 X)).sheafTensorOnSheaves.obj M)) := by
    rw [codimensionLocus_id_pos (by omega)]
    exact isZero_extendFromOpen_bot _
  rw [← hz, h0.eq_of_tgt ((extendFromOpenUnit _ _).app _) 0, Abelian.Ext.mk₀_zero,
    Abelian.Ext.zero_comp]

omit [Smooth X.hom] [Smooth Y.hom] in
/-- The classes of a degree whose part is empty vanish. -/
theorem classes_of_locus_eq_bot (f : X ⟶ Y) {δ n : ℕ} (h : codimensionLocus f δ n = ⊥)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {x : ∀ n, Abelian.Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n}
    (hx : x ∈ codimensionClasses f δ M N) : x n = 0 := by
  obtain ⟨z, hz⟩ := hx n
  have h0 : IsZero ((extendFromOpen (codimensionLocus f δ n) (differentialOperatorSheaf X)).obj
      ((transferBimodule f).sheafTensorOnSheaves.obj M)) := by
    rw [h]
    exact isZero_extendFromOpen_bot _
  rw [← hz, h0.eq_of_tgt ((extendFromOpenUnit _ _).app _) 0, Abelian.Ext.mk₀_zero,
    Abelian.Ext.zero_comp]

omit [Smooth X.hom] [Smooth Y.hom] in
/-- Every class occurs in a degree whose part is everything. -/
theorem exists_classes_of_locus_eq_top (f : X ⟶ Y) {δ n : ℕ} (h : codimensionLocus f δ n = ⊤)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (e : Abelian.Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n) :
    ∃ x ∈ codimensionClasses f δ M N, x n = e := by
  refine ⟨Function.update 0 n e, fun m => ?_, Function.update_self ..⟩
  by_cases hm : m = n
  · subst hm
    let η := (extendFromOpenUnit (codimensionLocus f δ m) (differentialOperatorSheaf X)).app
      ((transferBimodule f).sheafTensorOnSheaves.obj M)
    have hη : IsIso η := by
      change IsIso ((extendFromOpenUnit (codimensionLocus f δ m)
        (differentialOperatorSheaf X)).app _)
      rw [h]
      exact isIso_extendFromOpenUnit_top _ _
    refine ⟨(Abelian.Ext.mk₀ (@inv _ _ _ _ η hη)).comp e (zero_add m), ?_⟩
    refine (Abelian.Ext.mk₀_comp_mk₀_assoc η _ e).trans ?_
    rw [IsIso.hom_inv_id]
    exact (Abelian.Ext.mk₀_id_comp e).trans (Function.update_self m e 0).symm
  · exact ⟨0, by rw [Abelian.Ext.comp_zero, Function.update_of_ne hm]; rfl⟩

/-- The affine line over the point has codimension one, not zero, and zero shifted down by one. -/
theorem codimensionLocus_line :
    let A : Over (Spec (CommRingCat.of k)) :=
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial Unit k))))
    let f : A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk A.hom
    codimensionLocus f 0 1 = ⊤ ∧ codimensionLocus f 0 0 = ⊥ ∧ codimensionLocus f 1 0 = ⊤ := by
  intro A f
  have key : dimensionPairLocus f (1, 0) = ⊤ := by
    rw [dimensionPairLocus, DimensionTests.dimensionLocus_line,
      DimensionTests.dimensionLocus_point]
    exact inf_idem _
  have h1 : codimensionLocus f 0 1 = ⊤ :=
    top_le_iff.1 (key.ge.trans (le_iSup₂ (f := fun p _ => dimensionPairLocus f p) (1, 0) rfl))
  refine ⟨h1, ?_, top_le_iff.1 (key.ge.trans
    (le_iSup₂ (f := fun p _ => dimensionPairLocus f p) (1, 0) rfl))⟩
  simpa [h1] using codimensionLocus_disjoint f 0 (Nat.zero_ne_one)

/-- Along the structure map of the line the classes live in degree one alone, and in degree zero
alone after shifting down by one. -/
theorem classes_line :
    let A : Over (Spec (CommRingCat.of k)) :=
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial Unit k))))
    let f : A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk A.hom
    ∀ [Smooth A.hom] [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom] {M N},
      (∀ x ∈ codimensionClasses f 0 M N, x 0 = 0) ∧
        (∀ e, ∃ x ∈ codimensionClasses f 0 M N, x 1 = e) ∧
          ∀ e, ∃ x ∈ codimensionClasses f 1 M N, x 0 = e := by
  intro A f _ _ M N
  obtain ⟨h₁, h₂, h₃⟩ := codimensionLocus_line (k := k)
  exact ⟨fun x hx => classes_of_locus_eq_bot f h₂ hx, exists_classes_of_locus_eq_top f h₁,
    exists_classes_of_locus_eq_top f h₃⟩

section Parts

variable [CharZero k] [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A family consists of classes graded by codimension exactly when each of its members is fixed by
the projection onto its part. -/
theorem mem_iff (f : X ⟶ Y) (δ : ℕ) (M : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (x : ∀ n, Abelian.Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n) :
    x ∈ codimensionClasses f δ M N ↔ ∀ n,
      (Abelian.Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
        (isClosed_codimensionLocus f δ n)).app _)).comp (x n) (zero_add n) = x n :=
  mem_codimensionClasses_iff

/-- On a part that is neither empty nor everything some classes of degree zero live, but not all:
between the inverse images of the functions there is one that is not zero, and the identity is
none. -/
theorem classes_of_proper_part (f : X ⟶ Y) (δ : ℕ) (h₀ : codimensionLocus f δ 0 ≠ ⊥)
    (h₁ : codimensionLocus f δ 0 ≠ ⊤) :
    let O := (transferBimodule f).sheafTensorOnSheaves.obj (structureModule Y)
    (∃ x ∈ codimensionClasses f δ (structureModule Y) O, x 0 ≠ 0) ∧
      ∀ x ∈ codimensionClasses f δ (structureModule Y) O, x 0 ≠ Abelian.Ext.mk₀ (𝟙 O) :=
  SatakeTheory.exists_codimensionClasses_proper f δ h₀ h₁

end Parts

variable (k) in
/-- The union of a point and a line over the point has such parts. -/
theorem exists_proper_part : ∃ (X : Over (Spec (CommRingCat.of k))) (_ : Smooth X.hom)
    (f : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))), ∀ δ ≤ 1,
      codimensionLocus f δ 0 ≠ ⊥ ∧ codimensionLocus f δ 0 ≠ ⊤ :=
  SatakeTheory.exists_codimensionLocus_proper k

/-- Along a smooth map the classes graded by codimension are the maps from `W` to the de Rham direct
image of `N` shifted by `-δ`, naturally in `W`. -/
theorem exists_equiv_directImage [CharZero k] [IsAlgClosed k] (f : X ⟶ Y) [Smooth f.left]
    [CompactSpace X.left]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))] (δ : ℕ)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ∃ c : ∀ W, codimensionClasses f δ W N ≃+
        ((DerivedCategory.singleFunctor _ 0).obj W ⟶
          ((directImage f).obj ((DerivedCategory.singleFunctor _ 0).obj N))⟦-(δ : ℤ)⟧),
      ∀ {W W' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (g : W' ⟶ W) x y,
        y.1 = gradedPre ((transferBimodule f).sheafTensorOnSheaves.map g) x.1 →
          c W' y = (DerivedCategory.singleFunctor _ 0).map g ≫ c W x :=
  SatakeTheory.exists_codimensionClasses_equiv f δ N

section Graded

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] {A B D : C}

/-- In degree zero the product is the composite. -/
theorem gradedComp_zero (x : ∀ i, Abelian.Ext A B i) (y : ∀ j, Abelian.Ext B D j) :
    gradedComp x y 0 = (x 0).comp (y 0) (zero_add 0) := by
  have h : ∀ p : {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal 0}, p.1 = (0, 0) := fun p => by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 p.2
    exact Prod.ext (by omega) (by omega)
  rw [gradedComp, Finset.sum_eq_single ⟨(0, 0), by simp⟩
    (fun p _ hp => absurd (Subtype.ext (h p)) hp) (fun h => absurd (Finset.mem_attach _ _) h)]

/-- A product by a family living in degree `j` shifts degrees by `j`. -/
theorem gradedComp_single (x : ∀ i, Abelian.Ext A B i) (y : ∀ j, Abelian.Ext B D j) {j : ℕ}
    (hy : ∀ i ≠ j, y i = 0) (i : ℕ) : gradedComp x y (i + j) = (x i).comp (y j) rfl := by
  rw [gradedComp, Finset.sum_eq_single ⟨(i, j), Finset.HasAntidiagonal.mem_antidiagonal.2 rfl⟩ ?_
    (fun h => absurd (Finset.mem_attach _ _) h)]
  intro p _ hp
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 p.2
  rw [hy p.1.2 fun e => hp (Subtype.ext (Prod.ext (show p.1.1 = i by omega) e)), Abelian.Ext.comp_zero]

/-- Following by the identity changes nothing. -/
theorem gradedPost_id (x : ∀ i, Abelian.Ext A B i) : gradedPost x (𝟙 B) = x :=
  funext fun n => Abelian.Ext.comp_mk₀_id (x n)

/-- Preceding by the identity changes nothing. -/
theorem gradedPre_id (x : ∀ i, Abelian.Ext A B i) : gradedPre (𝟙 A) x = x :=
  funext fun n => Abelian.Ext.mk₀_id_comp (x n)

end Graded

end LanglandsSatake.CodimensionClassesTests

end
