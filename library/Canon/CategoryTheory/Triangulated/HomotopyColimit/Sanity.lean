import Canon.CategoryTheory.Triangulated.HomotopyColimit
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Category.Grp.AB

universe w

namespace CategoryTheory

open Limits Pretriangulated ZeroObject Opposite

section Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- For every object `A` of a triangulated category, the representable functor `C(A, -)` to
abelian groups is homological.
Catalogue: ht-def-homological-functor. -/
theorem isHomological_preadditiveCoyoneda (A : C) :
    (preadditiveCoyoneda.obj (op A)).IsHomological :=
  inferInstance

/-- A homological functor that preserves sums takes every sum, of any size, to the sum of the
values: the comparison map `∐ⱼ E(Xⱼ) ⟶ E(∐ⱼ Xⱼ)` is an isomorphism.
Catalogue: ht-def-homological-functor-2. -/
theorem Functor.IsHomologicalPreservingCoproducts.isIso_sigmaComparison {A : Type*} [Category* A]
    [Abelian A] (E : C ⥤ A) [E.IsHomologicalPreservingCoproducts.{w}] {J : Type w} (X : J → C)
    [HasCoproduct X] [HasCoproduct fun j => E.obj (X j)] :
    IsIso (sigmaComparison E X) := by
  have := Functor.IsHomologicalPreservingCoproducts.preservesCoproducts (E := E) J
  infer_instance

/-- A constant functor with a nonzero value is not a homological functor preserving sums: it
does not send the zero morphism of the zero object to zero.
Catalogue: ht-def-homological-functor-2. -/
theorem not_isHomologicalPreservingCoproducts_const {A : Type*} [Category* A] [Abelian A]
    (N : A) (hN : ¬ IsZero N) :
    ¬ ((Functor.const C).obj N).IsHomologicalPreservingCoproducts.{w} := by
  intro h
  apply hN
  rw [IsZero.iff_id_eq_zero]
  simpa using ((Functor.const C).obj N).map_zero (0 : C) (0 : C)

variable {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1)) [HasCoproduct X]

/-- The maps of a homotopy colimit are compatible with the sequence: `φ (n + 1) ∘ f n = φ n`.
Catalogue: ht-def-homotopy-colimit-7. -/
theorem IsHomotopyColimit.comp_eq {Z : C} {φ : ∀ n, X n ⟶ Z} (h : IsHomotopyColimit f φ)
    (n : ℕ) : f n ≫ φ (n + 1) = φ n := by
  obtain ⟨δ, hT⟩ := h
  have h : sequenceOneSubShift f ≫ Sigma.desc φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h0 : Sigma.ι X n ≫ sequenceOneSubShift f ≫ Sigma.desc φ = Sigma.ι X n ≫ 0 := by rw [h]
  rw [← Category.assoc, ι_sequenceOneSubShift, Preadditive.sub_comp, Category.assoc,
    Sigma.ι_desc, Sigma.ι_desc, comp_zero, sub_eq_zero] at h0
  exact h0.symm

/-- Every sequence whose coproduct exists has a homotopy colimit.
Catalogue: ht-def-homotopy-colimit-7. -/
theorem exists_isHomotopyColimit : ∃ (Z : C) (φ : ∀ n, X n ⟶ Z), IsHomotopyColimit f φ := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle (sequenceOneSubShift f)
  refine ⟨Z, fun n => Sigma.ι X n ≫ g, δ, ?_⟩
  have hg : Sigma.desc (fun n => Sigma.ι X n ≫ g) = g :=
    Sigma.hom_ext _ _ fun n => Sigma.ι_desc _ _
  rw [hg]
  exact hT

/-- If every map of the sequence is zero, every homotopy colimit is a zero object (then `1 - f`
is the identity).
Catalogue: ht-def-homotopy-colimit-7. -/
theorem IsHomotopyColimit.isZero_of_forall_eq_zero {Z : C} {φ : ∀ n, X n ⟶ Z}
    (hf : ∀ n, f n = 0) (h : IsHomotopyColimit f φ) : IsZero Z := by
  obtain ⟨δ, hT⟩ := h
  have h1 : sequenceOneSubShift f = 𝟙 _ := Sigma.hom_ext _ _ fun n => by
    rw [ι_sequenceOneSubShift, hf, zero_comp, sub_zero, Category.comp_id]
  refine Triangle.isZero₃_of_isIso₁ _ hT ?_
  show IsIso (sequenceOneSubShift f)
  rw [h1]
  infer_instance

/-- A homotopy colimit of a sequence in a triangulated category is a weak colimit of it.
Catalogue: ht-def-weak-colimit. -/
theorem IsHomotopyColimit.isWeakSequentialColimit {Z : C} {φ : ∀ n, X n ⟶ Z}
    (h : IsHomotopyColimit f φ) : IsWeakSequentialColimit f φ where
  w := IsHomotopyColimit.comp_eq f h
  exists_desc Y g hg := by
    obtain ⟨δ, hT⟩ := h
    obtain ⟨k, hk⟩ : ∃ k : Z ⟶ Y, Sigma.desc g = Sigma.desc φ ≫ k :=
      Triangle.yoneda_exact₂ _ hT (Sigma.desc g) (by
      show sequenceOneSubShift f ≫ Sigma.desc g = 0
      refine Sigma.hom_ext _ _ fun n => ?_
      rw [← Category.assoc, ι_sequenceOneSubShift, Preadditive.sub_comp, Category.assoc,
        Sigma.ι_desc, Sigma.ι_desc, hg, sub_self, comp_zero])
    refine ⟨k, fun n => ?_⟩
    have hn : Sigma.ι X n ≫ Sigma.desc g = Sigma.ι X n ≫ Sigma.desc φ ≫ k := by rw [hk]
    rw [Sigma.ι_desc, ← Category.assoc, Sigma.ι_desc] at hn
    exact hn.symm

end Pretriangulated

section Weak

variable {D : Type*} [Category* D]

/-- The constant sequence of identities on `A`, with the identities of `A`, is a weak colimit.
Catalogue: ht-def-weak-colimit. -/
theorem isWeakSequentialColimit_const (A : D) :
    IsWeakSequentialColimit (X := fun _ => A) (fun _ => 𝟙 A) (fun _ => 𝟙 A) where
  w _ := Category.id_comp _
  exists_desc Y g hg := ⟨g 0, fun n => by
    induction n with
    | zero => exact Category.id_comp _
    | succ n ih =>
      rw [Category.id_comp] at ih ⊢
      rw [ih, ← hg n, Category.id_comp]⟩

/-- Non-instance: in a preadditive category, the zero maps from the constant sequence of
identities on `A` form a weak colimit only if `A` is zero.
Catalogue: ht-def-weak-colimit. -/
theorem isZero_of_isWeakSequentialColimit_zero [Preadditive D] (A B : D)
    (h : IsWeakSequentialColimit (X := fun _ => A) (fun _ => 𝟙 A) (fun _ => (0 : A ⟶ B))) :
    IsZero A := by
  obtain ⟨k, hk⟩ := h.exists_desc A (fun _ => 𝟙 A) (fun _ => Category.id_comp _)
  rw [IsZero.iff_id_eq_zero, ← hk 0, zero_comp]

end Weak

section Hull

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace ObjectProperty

/-- `⟨S⟩₊` contains every zero object, also when `S` is empty.
Catalogue: ht-def-extension-closed-hull-of-a-class-of-objects. -/
theorem coproductConeClosure_of_isZero (S : ObjectProperty C) {X : C} (hX : IsZero X) :
    S.coproductConeClosure.{w} X := by
  intro Q _ hsum _
  have := hsum PEmpty.{w + 1}
  let c : Cocone (Functor.empty.{w} C) :=
    { pt := X
      ι := { app := fun j => j.as.elim, naturality := fun j => j.as.elim } }
  exact Q.prop_of_isColimit (isColimitChangeEmptyCocone C hX.isInitial c (Iso.refl _))
    (fun j => j.as.elim)

/-- `⟨S⟩₊` is closed under suspension `⟦1⟧`.
Catalogue: ht-def-extension-closed-hull-of-a-class-of-objects. -/
theorem coproductConeClosure_shift (S : ObjectProperty C) {X : C}
    (hX : S.coproductConeClosure.{w} X) : S.coproductConeClosure.{w} (X⟦(1 : ℤ)⟧) := by
  intro Q hS hsum hcone
  exact hcone _ (contractible_distinguished₂ X) (hX Q hS hsum hcone)
    (coproductConeClosure_of_isZero S (isZero_zero C) Q hS hsum hcone)

/-- The hull of the empty class consists exactly of the zero objects (sums and cones of zero
objects are zero).
Catalogue: ht-def-extension-closed-hull-of-a-class-of-objects. -/
theorem coproductConeClosure_bot_iff (X : C) :
    (⊥ : ObjectProperty C).coproductConeClosure.{w} X ↔ IsZero X := by
  refine ⟨fun hX => hX (fun Y => IsZero Y) bot_le (fun J => ⟨?_⟩)
    (fun T hT h₁ h₂ => Triangle.isZero₃_of_isZero₁₂ T hT h₁ h₂), fun hX =>
    coproductConeClosure_of_isZero _ hX⟩
  rintro Y ⟨h⟩
  rw [IsZero.iff_id_eq_zero]
  exact h.isColimit.hom_ext fun j => (h.prop_diag_obj j).eq_of_src _ _

end ObjectProperty

end Hull

section Inhabitant

open ShortComplex

/-- Homology of short complexes commutes with coproducts when coproducts are exact. -/
noncomputable instance preservesColimitsOfShape_discrete_homologyFunctor {A : Type*}
    [Category* A] [Abelian A] (J : Type*) [HasColimitsOfShape (Discrete J) A]
    [HasExactColimitsOfShape (Discrete J) A] :
    PreservesColimitsOfShape (Discrete J) (ShortComplex.homologyFunctor A) where
  preservesColimit {F} := by
    refine preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone F) ?_
    let S : ShortComplex (Discrete J ⥤ A) :=
      ShortComplex.mk (Functor.whiskerLeft F π₁Toπ₂) (Functor.whiskerLeft F π₂Toπ₃)
        (by ext j; exact (F.obj j).zero)
    let τ : ∀ j : Discrete J, (evaluation (Discrete J) A).obj j ⟶ colim :=
      fun j => { app := fun G => colimit.ι G j }
    have hι : ∀ j, homologyMap ((colimitCocone F).ι.app j) =
        (S.mapHomologyIso ((evaluation (Discrete J) A).obj j)).hom ≫
          colimit.ι S.homology j ≫ (S.mapHomologyIso colim).inv :=
      fun j => S.homologyMap_mapNatTrans (τ j)
    let ν : F ⋙ ShortComplex.homologyFunctor A ≅ S.homology :=
      Discrete.natIso fun j => S.mapHomologyIso ((evaluation (Discrete J) A).obj j)
    exact IsColimit.ofIsoColimit
      ((IsColimit.precomposeHomEquiv ν _).symm (colimit.isColimit S.homology))
      (Cocone.ext (S.mapHomologyIso colim).symm fun j =>
        (Category.assoc _ _ _).trans (hι j).symm)

/-- The short complex of a complex at `i` is computed degreewise, so it commutes with
coproducts. -/
noncomputable instance preservesColimitsOfShape_discrete_shortComplexFunctor {A : Type*}
    [Category* A] [Abelian A] {ι : Type*} (c : ComplexShape ι) (i : ι) (J : Type*)
    [HasColimitsOfShape (Discrete J) A] :
    PreservesColimitsOfShape (Discrete J) (HomologicalComplex.shortComplexFunctor A c i) where
  preservesColimit := ⟨fun hs => ⟨ShortComplex.isColimitOfIsColimitπ _
    (isColimitOfPreserves (HomologicalComplex.eval A c (c.prev i)) hs)
    (isColimitOfPreserves (HomologicalComplex.eval A c i) hs)
    (isColimitOfPreserves (HomologicalComplex.eval A c (c.next i)) hs)⟩⟩

/-- The homology of complexes commutes with coproducts when coproducts are exact. -/
noncomputable instance preservesColimitsOfShape_discrete_homologicalComplex_homologyFunctor
    {A : Type*} [Category* A] [Abelian A] {ι : Type*} (c : ComplexShape ι) (i : ι) (J : Type*)
    [HasColimitsOfShape (Discrete J) A] [HasExactColimitsOfShape (Discrete J) A] :
    PreservesColimitsOfShape (Discrete J) (HomologicalComplex.homologyFunctor A c i) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    (HomologicalComplex.shortComplexFunctor A c i ⋙ ShortComplex.homologyFunctor A))

/-- Let `c` be a colimit cocone and `d` a cocone whose image under `G` is a colimit. If some
`r : d.pt ⟶ c.pt` is compatible with the legs, then `G` also takes `c` to a colimit (`c.pt` is a
retract of `d.pt` compatibly with the legs). -/
noncomputable def isColimitMapCoconeOfRetract {K B J : Type*} [Category* K] [Category* B]
    [Category* J] (G : K ⥤ B) {F : J ⥤ K} {c d : Cocone F} (hc : IsColimit c)
    (hd : IsColimit (G.mapCocone d)) (r : d.pt ⟶ c.pt) (hr : ∀ j, d.ι.app j ≫ r = c.ι.app j) :
    IsColimit (G.mapCocone c) := by
  have hsr : hc.desc d ≫ r = 𝟙 c.pt := hc.hom_ext fun j => by
    rw [hc.fac_assoc, hr, Category.comp_id]
  exact
    { desc := fun t => G.map (hc.desc d) ≫ hd.desc t
      fac := fun t j => by
        change G.map (c.ι.app j) ≫ _ = _
        rw [← G.map_comp_assoc, hc.fac]
        exact hd.fac t j
      uniq := fun t m hm => by
        have h1 : G.map r ≫ m = hd.desc t := hd.uniq t _ fun j => by
          change G.map (d.ι.app j) ≫ G.map r ≫ m = _
          rw [← G.map_comp_assoc, hr]
          exact hm j
        rw [← h1, ← G.map_comp_assoc, hsr, G.map_id, Category.id_comp] }

/-- Inhabitant: `H⁰ : K(Ab) ⥤ Ab`, cohomology in degree `0` on the homotopy category of cochain
complexes of abelian groups, is homological and takes sums to sums (sums of abelian groups are
exact). This is the algebraic counterpart of Schwede's `π₀ : SHC ⥤ Ab` (Example 5.5).
Catalogue: ht-def-homological-functor-2. -/
instance homologyZero_preservesSums : Functor.IsHomologicalPreservingCoproducts.{0}
    (HomotopyCategory.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ) 0) where
  preservesCoproducts J := ⟨fun {F} => by
    let Q := HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)
    let G := HomotopyCategory.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ) 0
    let X : J → CochainComplex AddCommGrpCat.{0} ℤ := fun j => (F.obj ⟨j⟩).as
    let e : Discrete.functor X ⋙ Q ≅ F := Discrete.natIso fun _ => Iso.refl _
    suffices PreservesColimit (Discrete.functor X ⋙ Q) G from preservesColimit_of_iso_diagram G e
    refine ⟨fun {c} hc => ⟨?_⟩⟩
    have h1 := isColimitOfPreserves (HomologicalComplex.homologyFunctor AddCommGrpCat.{0}
      (ComplexShape.up ℤ) 0) (colimit.isColimit (Discrete.functor X))
    have hd : IsColimit (G.mapCocone (Q.mapCocone (colimit.cocone (Discrete.functor X)))) :=
      (IsColimit.mapCoconeEquiv
        (HomotopyCategory.homologyFunctorFactors AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).symm
        h1)
    let u : ∀ j, X j ⟶ c.pt.as := fun j => Q.preimage (c.ι.app ⟨j⟩ : Q.obj (X j) ⟶ Q.obj c.pt.as)
    refine isColimitMapCoconeOfRetract G hc hd (Q.map (Sigma.desc u)) ?_
    rintro ⟨j⟩
    change Q.map (Sigma.ι X j) ≫ Q.map (Sigma.desc u) = _
    rw [← Q.map_comp, Sigma.ι_desc]
    exact Q.map_preimage _⟩

/-- Inhabitant, as a theorem: `H⁰ : K(Ab) ⥤ Ab` is a homological functor taking sums to sums
(`homologyZero_preservesSums`). It is not degenerate: `H⁰` of the complex `ℤ` in degree `0` is
`ℤ`, and sums are sums of nonzero groups.
Catalogue: ht-def-homological-functor-2. -/
theorem homologyZero_witness : Functor.IsHomologicalPreservingCoproducts.{0}
    (HomotopyCategory.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ) 0) :=
  homologyZero_preservesSums

end Inhabitant

section Agreement

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- Agreement with the source: a functor `E` from a triangulated category to abelian groups is
Mathlib's `Functor.IsHomological` iff for every distinguished triangle `T` the images under `E`
of `T.mor₁`, `T.mor₂`, `T.mor₃` form an exact sequence (at `E(B)` and at `E(C)`). Mathlib's
extra field, preservation of zero morphisms, is automatic: the triangle `0 ⟶ 0 ⟶ 0 ⟶ 0⟦1⟧`
forces `E(0) = 0`.
Catalogue: ht-def-homological-functor. -/
theorem isHomological_iff_forall_function_exact (E : C ⥤ AddCommGrpCat.{w}) :
    Functor.IsHomological E ↔ ∀ T ∈ distTriang C,
      Function.Exact (E.map T.mor₁) (E.map T.mor₂) ∧
        Function.Exact (E.map T.mor₂) (E.map T.mor₃) := by
  constructor
  · intro h T hT
    exact ⟨(ShortComplex.ab_exact_iff_function_exact _).1 (h.exact T hT),
      (ShortComplex.ab_exact_iff_function_exact _).1 (h.exact _ (rot_of_distTriang T hT))⟩
  · intro h
    have hex := (h _ (contractible_distinguished (0 : C))).1
    change Function.Exact (E.map (𝟙 (0 : C))) (E.map (0 : (0 : C) ⟶ 0)) at hex
    rw [show (0 : (0 : C) ⟶ 0) = 𝟙 0 from (isZero_zero C).eq_of_src _ _] at hex
    have hz : IsZero (E.obj 0) := by
      rw [IsZero.iff_id_eq_zero]
      ext y
      have hy := (hex y).2 ⟨y, by rw [E.map_id]; rfl⟩
      rw [E.map_id] at hy
      simpa using hy
    have := Functor.preservesZeroMorphisms_of_map_zero_object (F := E) hz.isoZero
    exact
      { toPreservesZeroMorphisms := this
        exact := fun T hT => (ShortComplex.ab_exact_iff_function_exact _).2 (h T hT).1 }

end Agreement

namespace TelescopePrep

/-- The quotient functor `C(Ab) ⥤ K(Ab)` from cochain complexes of abelian groups. -/
noncomputable abbrev quot :=
  HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)

/-- Homotopies on the summands of a coproduct of complexes assemble, degreewise, into a homotopy
on the coproduct. -/
noncomputable def homotopyOfSummands {J : Type} (X : J → CochainComplex AddCommGrpCat.{0} ℤ)
    {Y : CochainComplex AddCommGrpCat.{0} ℤ} (m₁ m₂ : ∐ X ⟶ Y)
    (h : ∀ j, Homotopy (Sigma.ι X j ≫ m₁) (Sigma.ι X j ≫ m₂)) : Homotopy m₁ m₂ := by
  let c := colimit.cocone (Discrete.functor X)
  have hi : ∀ p, IsColimit ((HomologicalComplex.eval _ _ p).mapCocone c) :=
    fun p => isColimitOfPreserves _ (colimit.isColimit _)
  let s : ∀ p q, Cocone (Discrete.functor X ⋙ HomologicalComplex.eval _ _ p) := fun p q =>
    { pt := Y.X q
      ι := Discrete.natTrans fun j => (h j.as).hom p q }
  let H : ∀ p q, (∐ X).X p ⟶ Y.X q := fun p q => (hi p).desc (s p q)
  have e : ∀ j, (fun a b => (Sigma.ι X j).f a ≫ H a b) = (h j).hom :=
    fun j => funext fun a => funext fun b => (hi a).fac (s a b) ⟨j⟩
  exact
  { hom := H
    zero := fun p q hpq => (hi p).hom_ext fun ⟨j⟩ =>
      ((hi p).fac (s p q) ⟨j⟩).trans (((h j).zero p q hpq).trans comp_zero.symm)
    comm := fun p => (hi p).hom_ext fun ⟨j⟩ => by
      change (Sigma.ι X j).f p ≫ _ = (Sigma.ι X j).f p ≫ _
      rw [Preadditive.comp_add, Preadditive.comp_add, ← dNext_comp_left, ← prevD_comp_left,
        e j, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
      exact (h j).comm p }

/-- The quotient functor `C(Ab) ⥤ K(Ab)` takes a coproduct of complexes to a coproduct: a map out
of the sum is determined up to homotopy by its restrictions (`homotopyOfSummands`). -/
noncomputable def isColimitQuotientMapCocone {J : Type}
    (X : J → CochainComplex AddCommGrpCat.{0} ℤ) :
    IsColimit (quot.mapCocone (colimit.cocone (Discrete.functor X))) where
  desc t := quot.map (Sigma.desc fun j => quot.preimage (t.ι.app ⟨j⟩))
  fac t := fun ⟨j⟩ => by
    change quot.map (Sigma.ι X j) ≫ quot.map _ = _
    rw [← quot.map_comp, Sigma.ι_desc]
    exact quot.map_preimage _
  uniq t m hm := by
    obtain ⟨m', rfl⟩ := quot.map_surjective m
    exact HomotopyCategory.eq_of_homotopy _ _ (homotopyOfSummands X _ _ fun j =>
      HomotopyCategory.homotopyOfEq _ _ (by
        refine (quot.map_comp _ _).trans ?_
        rw [Sigma.ι_desc]
        exact (hm ⟨j⟩).trans (quot.map_preimage _).symm))

/-- The abelian group `ℤ`, as a cochain complex concentrated in degree `0`. -/
noncomputable abbrev intComplex : CochainComplex AddCommGrpCat.{0} ℤ :=
  (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj (AddCommGrpCat.of ℤ)

/-- The constant sequence `n ↦ ℤ` (in degree `0`) in `K(Ab)`. -/
noncomputable abbrev telescopeObj : ℕ → HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ) :=
  fun _ => quot.obj intComplex

/-- Multiplication by `2`, the maps of the telescope `ℤ --2--> ℤ --2--> ⋯` in `K(Ab)`. -/
noncomputable def twoMap (n : ℕ) : telescopeObj n ⟶ telescopeObj (n + 1) :=
  (2 : ℤ) • 𝟙 (quot.obj intComplex)

/-- The sum `∐ₙ ℤ` of the telescope exists in `K(Ab)`. -/
noncomputable instance hasCoproduct_telescopeObj : HasCoproduct telescopeObj :=
  haveI : HasColimit (Discrete.functor (fun _ : ℕ => intComplex) ⋙ quot) :=
    ⟨⟨⟨_, isColimitQuotientMapCocone _⟩⟩⟩
  hasColimit_of_iso (F := Discrete.functor (fun _ : ℕ => intComplex) ⋙ quot)
    (Discrete.natIso fun _ => Iso.refl _)

end TelescopePrep

namespace TelescopePrep

/-- The homotopy colimit `ℤ[1/2]` of `ℤ --2--> ℤ --2--> ⋯` in `K(Ab)` (chosen cone of `1 - 2`). -/
noncomputable def telescopeHocolim : HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ) :=
  (exists_isHomotopyColimit twoMap).choose

/-- The canonical maps `ℤ ⟶ hocolim` of the telescope. -/
noncomputable def telescopeHocolimι : ∀ n, telescopeObj n ⟶ telescopeHocolim :=
  (exists_isHomotopyColimit twoMap).choose_spec.choose

/-- `telescopeHocolim` is a homotopy colimit of the telescope. -/
theorem isHomotopyColimit_telescope :
    Pretriangulated.IsHomotopyColimit twoMap telescopeHocolimι :=
  (exists_isHomotopyColimit twoMap).choose_spec.choose_spec

end TelescopePrep

open TelescopePrep in
/-- Inhabitant: the homotopy colimit of `ℤ --2--> ℤ --2--> ⋯` in the homotopy category `K(Ab)`
of cochain complexes of abelian groups is a weak colimit of the telescope (Schwede, *Symmetric
spectra*, Chapter II, Remark 5.9: homotopy colimits are weak colimits).
Catalogue: ht-def-weak-colimit. -/
theorem weakColim_telescope_prepWitness :
    IsWeakSequentialColimit twoMap telescopeHocolimι :=
  IsHomotopyColimit.isWeakSequentialColimit twoMap isHomotopyColimit_telescope

end CategoryTheory

