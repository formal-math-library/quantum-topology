/-
The projective line with its two charts, its line bundles, and their Čech sections.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystem
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# The projective line with its two torus-stable charts

Rings of functions spanned by monomials in monoids of weights, the projective line covered by
the charts around its two fixed points, the line bundles `O(k)` on its product with a point, and
the scalars that describe their Čech cochains in each weight.  These are examples for the
pushforward along a projection.
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.ProjectiveLine

open CategoryTheory Limits LaurentPolynomial LaurentCoaction TensorProduct

/-! ### The ordered complex at an open and a weight -/

section Components

variable {ι : Type} [LinearOrder ι] [Fintype ι] {Q : Type} [Preorder Q]
  {Y : GradedRingDiagram Q} (G : Finset ι ⥤ Y.Modules) (A : Y.Site)

/-- The sections of a product of modules are the families of sections. -/
theorem bijective_components {J : Type} [Finite J] (f : J → Y.Modules) (A : Y.Site) :
    Function.Bijective fun (y : (evalAt A).obj (∏ᶜ f)) (j : J) =>
      (evalAt A).map (Pi.π f j) y := by
  have := Fintype.ofFinite J
  let e := PreservesProduct.iso (evalAt A) f ≪≫ ModuleCat.piIsoPi _
  convert e.toLinearEquiv.bijective using 1
  funext y j
  have h : e.hom ≫ ModuleCat.ofHom (LinearMap.proj j) = (evalAt A).map (Pi.π f j) := by
    simp [e, ModuleCat.piIsoPi_hom_ker_subtype]
    exact piComparison_comp_π (evalAt A) f j
  exact (ConcreteCategory.congr_hom h y).symm

/-- At an open and weight the complex is exact in degree zero when the differential is injective. -/
theorem subsingleton_homology_zero :
    Subsingleton (((FinsetComplex.complex G).homology 0).obj.obj A) ↔
      Function.Injective ((evalAt A).map (FinsetComplex.d G 0)) := by
  have hiso := ((evalAt A).mapIso (ShortComplex.homologyMapIso
    ((FinsetComplex.complex G).isoSc' 0 0 1 (by simp) (by simp)))) ≪≫
    (((FinsetComplex.complex G).sc' 0 0 1).mapHomologyIso (evalAt A)).symm
  refine (Equiv.subsingleton_congr hiso.toLinearEquiv.toEquiv).trans ?_
  rw [← ModuleCat.isZero_iff_subsingleton, ← ShortComplex.exact_iff_isZero_homology,
    ShortComplex.exact_iff_mono _ (by
      show (evalAt A).map ((FinsetComplex.complex G).d 0 0) = 0
      rw [HomologicalComplex.shape _ _ _ (by simp), Functor.map_zero]),
    ModuleCat.mono_iff_injective]
  show Function.Injective ((evalAt A).map ((FinsetComplex.complex G).d 0 1)) ↔ _
  rw [FinsetComplex.complex_d]
  exact Iff.rfl

/-- With two indices it is exact in degree one when the differential is surjective. -/
theorem subsingleton_homology_one (hι : Fintype.card ι = 2) :
    Subsingleton (((FinsetComplex.complex G).homology 1).obj.obj A) ↔
      Function.Surjective ((evalAt A).map (FinsetComplex.d G 0)) := by
  have hiso := ((evalAt A).mapIso (ShortComplex.homologyMapIso
    ((FinsetComplex.complex G).isoSc' 0 1 2 (by simp) (by simp)))) ≪≫
    (((FinsetComplex.complex G).sc' 0 1 2).mapHomologyIso (evalAt A)).symm
  refine (Equiv.subsingleton_congr hiso.toLinearEquiv.toEquiv).trans ?_
  have hg : (FinsetComplex.complex G).d 1 2 = 0 :=
    FinsetComplex.hom_ext _ fun s hs => absurd (s.card_le_univ) (by omega)
  rw [← ModuleCat.isZero_iff_subsingleton, ← ShortComplex.exact_iff_isZero_homology,
    ShortComplex.exact_iff_epi _ (by
      show (evalAt A).map ((FinsetComplex.complex G).d 1 2) = 0
      rw [hg, Functor.map_zero]),
    ModuleCat.epi_iff_surjective]
  show Function.Surjective ((evalAt A).map ((FinsetComplex.complex G).d 0 1)) ↔ _
  rw [FinsetComplex.complex_d]
  exact Iff.rfl

end Components

/-! ### The projective line -/

/-- The coaction on a monoid algebra of weights. -/
def coneCoaction (M : AddSubmonoid ℤ) :
    AddMonoidAlgebra ℂ M →ₐ[ℂ] (AddMonoidAlgebra ℂ M)[T;T⁻¹] :=
  AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ M)[T;T⁻¹] M
    { toFun := fun n => C (AddMonoidAlgebra.single n.toAdd 1) * T (n.toAdd : ℤ)
      map_one' := by simp [← AddMonoidAlgebra.one_def]
      map_mul' := fun m n => by
        rw [toAdd_mul, AddSubmonoid.coe_add, T_add, mul_mul_mul_comm, ← map_mul,
          AddMonoidAlgebra.single_mul_single, mul_one] }

/-- It multiplies the monomial of exponent `n` by `T ^ n`. -/
theorem coneCoaction_single (M : AddSubmonoid ℤ) (n : M) (c : ℂ) :
    coneCoaction M (AddMonoidAlgebra.single n c) =
      C (AddMonoidAlgebra.single n c) * T (n : ℤ) := by
  rw [coneCoaction, AddMonoidAlgebra.lift_single]
  show c • (C (AddMonoidAlgebra.single n (1 : ℂ)) * T (n : ℤ)) = _
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.smul_single,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- It is a coaction. -/
theorem isCoaction_coneCoaction (M : AddSubmonoid ℤ) : IsCoaction (coneCoaction M) := by
  refine ⟨fun r => ?_, fun r e => ?_⟩
  · induction r using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | single n c => rw [coneCoaction_single, eval₂_C_mul_T]; simp
  · induction r using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq, map_add,
        add_mul]
    | single n c =>
      rw [coneCoaction_single, coeff_C_mul_T]
      split_ifs with h
      · rw [coneCoaction_single, h]
      · simp

/-- There is nothing in a weight outside the monoid. -/
theorem eq_zero_of_notMem {M : AddSubmonoid ℤ} {d : ℤ} (hd : d ∉ M)
    {f : AddMonoidAlgebra ℂ M}
    (hf : f ∈ LaurentCoaction.piece (coneCoaction M) d) : f = 0 := by
  have key : ∀ g, (coneCoaction M g).coeff d = 0 := fun g => by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
    | single n c =>
      rw [coneCoaction_single, coeff_C_mul_T, if_neg]
      exact fun e => hd (e ▸ n.2)
  have h := key f
  rwa [(mem_piece _).1 hf, coeff_C_mul_T, if_pos rfl] at h

/-- The charts of a monoid of weights for every open. -/
def coneDiagram {P : Type} [Preorder P] (M : P → AddSubmonoid ℤ) (hM : Monotone M) :
    GradedRingDiagram P where
  ring U := AddMonoidAlgebra ℂ (M U)
  res h := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddSubmonoid.inclusion (hM h))
  res_self U f := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, hp, hq]
    | single n c => simp; rfl
  res_trans h h' f := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n c => simp; rfl
  coaction U := coneCoaction (M U)
  isCoaction U := isCoaction_coneCoaction (M U)
  res_equivariant h f := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n c =>
      simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      rw [coneCoaction_single, coneCoaction_single, eval₂_C_mul_T, coe_unitT_zpow]
      simp

/-- The weights of the functions on an intersection of the charts of the projective line. -/
def lineWeights (S : {s : Finset (Fin 2) // s.Nonempty}) : AddSubmonoid ℤ where
  carrier := {n | ((1 : Fin 2) ∉ S.1 → 0 ≤ n) ∧ ((0 : Fin 2) ∉ S.1 → n ≤ 0)}
  add_mem' h h' := ⟨fun hS => add_nonneg (h.1 hS) (h'.1 hS),
    fun hS => add_nonpos (h.2 hS) (h'.2 hS)⟩
  zero_mem' := ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- The intersection of more charts has more functions. -/
theorem monotone_lineWeights : Monotone lineWeights := fun _ _ hST _ hn =>
  ⟨fun h => hn.1 fun h' => h (hST h'), fun h => hn.2 fun h' => h (hST h')⟩

/-- The projective line with the charts around its two fixed points. -/
def projectiveLine : GradedRingDiagram {s : Finset (Fin 2) // s.Nonempty} :=
  coneDiagram lineWeights monotone_lineWeights

/-- The map to a point. -/
def toPoint {P : Type} [Preorder P] (X : GradedRingDiagram P) : Map X point where
  base _ := PUnit.unit
  base_monotone := monotone_const
  app U := Algebra.ofId ℂ (X.ring U)
  natural {U V} h r := (X.res h).commutes r
  equivariant U r := by
    show X.coaction U (algebraMap ℂ (X.ring U) r) =
      eval₂ _ (unitT (X.ring U)) (algebraMap ℂ ℂ[T;T⁻¹] r)
    erw [(X.coaction U).commutes r, LaurentPolynomial.algebraMap_apply,
      LaurentPolynomial.algebraMap_apply, eval₂_C]
    rfl

/-- Functions on the line times a point at the point `1` of the open orbit. -/
def evalOne (U : {s : Finset (Fin 2) // s.Nonempty} × PUnit) :
    (projectiveLine.prod point).ring U →ₐ[ℂ] ℂ :=
  (AddMonoidAlgebra.lift ℂ ℂ (lineWeights U.1) 1).comp
    ((Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).app U.1)

/-- Restriction keeps the value at a point of the orbit. -/
theorem evalOne_res {U V : {s : Finset (Fin 2) // s.Nonempty} × PUnit} (h : U ≤ V)
    (f : (projectiveLine.prod point).ring U) :
    evalOne V ((projectiveLine.prod point).res h f) = evalOne U f := by
  have key : ∀ g : AddMonoidAlgebra ℂ (lineWeights U.1),
      AddMonoidAlgebra.lift ℂ ℂ (lineWeights V.1) 1
        (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
          (AddSubmonoid.inclusion (monotone_lineWeights h.1)) g) =
      AddMonoidAlgebra.lift ℂ ℂ (lineWeights U.1) 1 g := fun g => by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n c => simp
  exact (congrArg (AddMonoidAlgebra.lift ℂ ℂ (lineWeights V.1) 1)
    ((Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).natural h.1 f).symm).trans
    (key _)

/-- The weights of the sections of `O(k)`. -/
def HasSection (k : ℤ) (A : (projectiveLine.prod point).Site) : Prop :=
  ((1 : Fin 2) ∉ A.pos.1.1 → 0 ≤ A.wt) ∧ ((0 : Fin 2) ∉ A.pos.1.1 → A.wt ≤ k)

/-- Multiplication by functions keeps these weights. -/
theorem HasSection.map {k : ℤ} {A B : (projectiveLine.prod point).Site} (f : A ⟶ B)
    (hA : HasSection k A) (hf : evalOne B.pos f.1 ≠ 0) : HasSection k B := by
  have hle : A.pos ≤ B.pos := by
    by_contra h
    exact hf ((congrArg (evalOne B.pos) (f.2.2 h)).trans (map_zero _))
  have hd : B.wt - A.wt ∈ lineWeights B.pos.1 := by
    by_contra h
    refine hf ((congrArg (AddMonoidAlgebra.lift ℂ ℂ (lineWeights B.pos.1) 1)
      (eq_zero_of_notMem h ?_)).trans (map_zero _))
    exact (Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).app_mem_piece
      (U := B.pos.1) f.2.1
  exact ⟨fun h => by have := hA.1 (fun h' => h (hle.1 h')); have := hd.1 h; omega,
    fun h => by have := hA.2 (fun h' => h (hle.1 h')); have := hd.2 h; omega⟩

/-- The sections of `O(k)` of one weight, inside the scalars. -/
def lineSections (k : ℤ) (A : (projectiveLine.prod point).Site) : Submodule ℂ ℂ where
  carrier := {r | ¬HasSection k A → r = 0}
  add_mem' h h' := fun e => by rw [h e, h' e, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' c _ h := fun e => by rw [h e, smul_zero]

/-- Multiplication by a function. -/
def lineMap (k : ℤ) {A B : (projectiveLine.prod point).Site} (f : A ⟶ B) :
    lineSections k A →ₗ[ℂ] lineSections k B where
  toFun r := ⟨r.1 * evalOne B.pos f.1, fun hB => by
    by_cases hA : HasSection k A
    · rw [show evalOne B.pos f.1 = 0 by by_contra h; exact hB (hA.map f h), mul_zero]
    · rw [r.2 hA, zero_mul]⟩
  map_add' r s := Subtype.ext (add_mul r.1 s.1 _)
  map_smul' c r := Subtype.ext (mul_assoc c r.1 _)

/-- The line bundle `O(k)` on the projective line times a point. -/
def lineBundle (k : ℤ) : (projectiveLine.prod point).Modules where
  obj :=
    { obj := fun A => ModuleCat.of ℂ (lineSections k A)
      map := fun f => ModuleCat.ofHom (lineMap k f)
      map_id := fun A => ModuleCat.hom_ext (LinearMap.ext fun (r : lineSections k A) =>
        Subtype.ext (by
        show r.1 * evalOne A.pos 1 = r.1
        rw [map_one, mul_one]))
      map_comp := fun {A B D} f g => ModuleCat.hom_ext (LinearMap.ext fun (r : lineSections k A) =>
        Subtype.ext (by
        show r.1 * evalOne D.pos (f ≫ g).1 = r.1 * evalOne B.pos f.1 * evalOne D.pos g.1
        rw [mul_assoc]
        congr 1
        by_cases h : B.pos ≤ D.pos
        · rw [Site.comp_coe, Site.compVal_eq f.2.2 _ h, map_mul, evalOne_res]
        · rw [Site.comp_coe, Site.compVal_of_not_le _ g h, g.2.2 h]
          simp)) }
  property A B c f g := ModuleCat.hom_ext (LinearMap.ext fun (r : lineSections k A) =>
    Subtype.ext (by
      show r.1 * evalOne B.pos (c • f.1 + g.1) =
        c * (r.1 * evalOne B.pos f.1) + r.1 * evalOne B.pos g.1
      rw [map_add, map_smul, smul_eq_mul]
      ring))

variable {k : ℤ} {j : ℤ} {pos : Finset (Fin 2) → {s : Finset (Fin 2) // s.Nonempty}}
  {hpos : ∀ {S T : Finset (Fin 2)}, S.Nonempty → S ⊆ T → pos S ≤ pos T}

variable (pos hpos k) in
/-- The restrictions of `O(k)` to the opens attached to the sets of charts. -/
abbrev lineSystem : Finset (Fin 2) ⥤ point.Modules :=
  (sndSystem pos hpos).obj (lineBundle k)


/-- The scalar of a section over an intersection of charts. -/
def sectionValue {s : Finset (Fin 2)} (hs : s.Nonempty)
    (x : (evalAt (⟨PUnit.unit, j⟩ : point.Site)).obj ((lineSystem k pos hpos).obj s)) : ℂ :=
  (sndAt x hs : lineSections k ⟨(pos s, PUnit.unit), j⟩).1

/-- A section is its scalar. -/
theorem sectionValue_injective {s : Finset (Fin 2)} (hs : s.Nonempty) :
    Function.Injective (sectionValue (k := k) (j := j) (pos := pos) (hpos := hpos) hs) :=
  fun _ _ h =>
  sndAt_ext fun _ => Subtype.ext h

/-- Restriction to more charts keeps the scalar. -/
theorem sectionValue_trans {s t : Finset (Fin 2)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (x : (evalAt (⟨PUnit.unit, j⟩ : point.Site)).obj ((lineSystem k pos hpos).obj s)) :
    sectionValue ht ((evalAt (⟨PUnit.unit, j⟩ : point.Site)).map
      (FinsetComplex.trans (lineSystem k pos hpos) h) x) = sectionValue hs x := by
  refine (congrArg (fun z : lineSections k _ => z.1)
    (sndTrans_apply _ hpos (lineBundle k) h hs ht _ x)).trans ?_
  show _ * evalOne _ _ = _
  refine (congrArg (_ * ·) ?_).trans (mul_one _)
  exact map_one (evalOne _)

/-- The scalar of the `i`th component of a zero cochain. -/
def chartValue (y : (evalAt (⟨PUnit.unit, j⟩ : point.Site)).obj
    (FinsetComplex.obj (lineSystem k pos hpos) 0)) (i : Fin 2) : ℂ :=
  sectionValue (Finset.singleton_nonempty i) ((evalAt (⟨PUnit.unit, j⟩ : point.Site)).map
    (FinsetComplex.proj (lineSystem k pos hpos) 0 {i}) y)

/-- The differential subtracts the scalars on the two charts. -/
theorem sectionValue_d (y : (evalAt (⟨PUnit.unit, j⟩ : point.Site)).obj
    (FinsetComplex.obj (lineSystem k pos hpos) 0)) :
    sectionValue Finset.univ_nonempty ((evalAt (⟨PUnit.unit, j⟩ : point.Site)).map
      (FinsetComplex.proj (lineSystem k pos hpos) 1 Finset.univ)
      ((evalAt (⟨PUnit.unit, j⟩ : point.Site)).map
        (FinsetComplex.d (lineSystem k pos hpos) 0) y)) =
      chartValue y 1 - chartValue y 0 := by
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hd : FinsetComplex.d (lineSystem k pos hpos) 0 ≫
      FinsetComplex.proj (lineSystem k pos hpos) 1 Finset.univ =
      FinsetComplex.proj (lineSystem k pos hpos) 0 {1} ≫
          FinsetComplex.trans _ (Finset.subset_univ {1}) -
        FinsetComplex.proj (lineSystem k pos hpos) 0 {0} ≫
          FinsetComplex.trans _ (Finset.subset_univ {0}) := by
    rw [FinsetComplex.d_proj _ 0 (by simp), Fin.sum_univ_two,
      FinsetComplex.proj_trans_congr _ 0 h0, FinsetComplex.proj_trans_congr _ 0 h1,
      show FinsetComplex.sign (0 : Fin 2) Finset.univ = 1 by decide,
      show FinsetComplex.sign (1 : Fin 2) Finset.univ = -1 by decide, one_zsmul, neg_one_zsmul,
      sub_eq_add_neg]
  have h := ConcreteCategory.congr_hom
    (congrArg (evalAt (⟨PUnit.unit, j⟩ : point.Site)).map hd) y
  rw [Functor.map_sub, Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
  refine (congrArg (sectionValue Finset.univ_nonempty) h).trans ?_
  rw [chartValue, chartValue,
    ← sectionValue_trans _ Finset.univ_nonempty (Finset.subset_univ {1}),
    ← sectionValue_trans _ Finset.univ_nonempty (Finset.subset_univ {0})]
  rfl

/-- The one overlap determines a cochain of degree one. -/
theorem eq_of_sectionValue {y z : (evalAt (⟨PUnit.unit, j⟩ : point.Site)).obj
    (FinsetComplex.obj (lineSystem k pos hpos) 1)}
    (h : sectionValue Finset.univ_nonempty ((evalAt (⟨PUnit.unit, j⟩ : point.Site)).map
        (FinsetComplex.proj (lineSystem k pos hpos) 1 Finset.univ) y) =
      sectionValue Finset.univ_nonempty ((evalAt (⟨PUnit.unit, j⟩ : point.Site)).map
        (FinsetComplex.proj (lineSystem k pos hpos) 1 Finset.univ) z)) : y = z := by
  refine (bijective_components _ _).1 (funext fun s => ?_)
  obtain ⟨s, hs⟩ := s
  obtain rfl : s = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hs)
  have := sectionValue_injective _ h
  rwa [FinsetComplex.proj, dif_pos hs] at this

/-- The weights of the sections on the two charts. -/
theorem hasSection_chart_iff (k j : ℤ) (i : Fin 2) :
    HasSection k ⟨(⟨{i}, Finset.singleton_nonempty i⟩, PUnit.unit), j⟩ ↔
      (i = 0 → 0 ≤ j) ∧ (i = 1 → j ≤ k) := by
  fin_cases i <;> simp [HasSection]

/-- On the overlap every weight has sections. -/
theorem hasSection_overlap (k j : ℤ) :
    HasSection k ⟨(⟨Finset.univ, Finset.univ_nonempty⟩, PUnit.unit), j⟩ :=
  ⟨fun h => absurd (Finset.mem_univ _) h, fun h => absurd (Finset.mem_univ _) h⟩

/-- The two charts determine a cochain of degree zero, and may be prescribed. -/
theorem exists_chartValue (a : Fin 2 → ℂ)
    (ha : ∀ i, ¬HasSection k ⟨(pos {i}, PUnit.unit), j⟩ → a i = 0) :
    ∃! y : (evalAt (⟨PUnit.unit, j⟩ : point.Site)).obj
      (FinsetComplex.obj (lineSystem k pos hpos) 0), ∀ i, chartValue y i = a i := by
  have hone : ∀ s : FinsetComplex.Simplex (Fin 2) 0, ∃ i, s.1 = {i} := fun s =>
    Finset.card_eq_one.1 s.2
  choose c hc using hone
  obtain ⟨y, hy⟩ := (bijective_components
    (fun s : FinsetComplex.Simplex (Fin 2) 0 => (lineSystem k pos hpos).obj s.1)
    (⟨PUnit.unit, j⟩ : point.Site)).2
    fun s => fun hS => (⟨a (c s), fun h => ha (c s) fun h' => h (by
      rw [hc s]
      exact h')⟩ : lineSections k ⟨(pos s.1, PUnit.unit), j⟩)
  refine ⟨y, fun i => ?_, fun z hz => ?_⟩
  · have h : c ⟨{i}, rfl⟩ = i := (Finset.singleton_injective (hc ⟨{i}, rfl⟩)).symm
    rw [chartValue, FinsetComplex.proj, dif_pos (Finset.card_singleton i)]
    refine (congrArg (sectionValue _) (congrFun hy ⟨{i}, rfl⟩)).trans ?_
    exact congrArg a h
  · refine (bijective_components _ _).1 (funext fun s => ?_)
    obtain ⟨s, hs⟩ := s
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs
    refine sectionValue_injective (Finset.singleton_nonempty i) ?_
    have h := (hz i)
    rw [chartValue, FinsetComplex.proj, dif_pos hs] at h
    refine h.trans (Eq.trans ?_ (congrArg (sectionValue _) (congrFun hy ⟨{i}, hs⟩)).symm)
    exact congrArg a (Finset.singleton_injective (hc ⟨{i}, hs⟩))

/-- A scalar on a chart without sections of the weight is zero. -/
theorem chartValue_eq_zero (y : (evalAt (⟨PUnit.unit, j⟩ : point.Site)).obj
    (FinsetComplex.obj (lineSystem k pos hpos) 0)) (i : Fin 2)
    (h : ¬HasSection k ⟨(pos {i}, PUnit.unit), j⟩) :
    chartValue y i = 0 :=
  (show lineSections k ⟨(pos {i}, PUnit.unit), j⟩ from
    sndAt ((evalAt (⟨PUnit.unit, j⟩ : point.Site)).map
      (FinsetComplex.proj (lineSystem k pos hpos) 0 {i}) y) (Finset.singleton_nonempty i)).2 h

end AlgebraicGeometry.GradedRingDiagram.ProjectiveLine

end
