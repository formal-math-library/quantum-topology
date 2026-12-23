import Canon.Lemmas.DerivedGeometry.Laft.FormsFamily
import Canon.Lemmas.DerivedGeometry.Postnikov.Diagrams

/-!
# Postnikov towers are functorial in maps into forms

A map `A ⟶ B ⊗ Ω(Δᵐ)` of connective algebras kills the kernel of each Postnikov stage, as the
forms have degree at most zero, so it descends to the stages. Thus the towers form a family of
diagrams functorial in maps into forms.

## Main definitions and results

* `DerivedGeometry.FormsFamily.ofVertices`: a family from its maps at the vertices of the shape.
* `DerivedGeometry.quotientForms`: a map into forms on quotients by dg ideals.
* `DerivedGeometry.eq_zero_of_mem_tensorForms_deg`: forms with coefficients vanishing above a
  degree vanish above it.
* `DerivedGeometry.stageForms`: the maps of stages.
* `DerivedGeometry.postnikovTowerForms`: the family of Postnikov towers.
-/

universe u

open CategoryTheory DirectSum Opposite CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Squares

variable {A B C A' B' C' : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ} {p : A ⟶ A'} {q : B ⟶ B'}
  {r : C ⟶ C'} {ψ : A ⟶ (tensorForms B).obj d} {ψ' : A' ⟶ (tensorForms B').obj d}
  {φ : B ⟶ (tensorForms C).obj d} {φ' : B' ⟶ (tensorForms C').obj d}

/-- A commutative square of maps into forms, extended to forms. -/
theorem tensorFormsHom_descForms (h : q ≫ φ' = φ ≫ (tensorFormsHom r).app d) :
    (tensorFormsHom q).app d ≫ descForms φ' ((formsIncl C').app d) =
      descForms φ ((formsIncl C).app d) ≫ (tensorFormsHom r).app d :=
  tensorForms_hom_ext
    (by rw [reassoc_of% constants_tensorFormsHom q d, constants_descForms, h,
      constants_descForms_assoc])
    (by rw [reassoc_of% formsIncl_tensorFormsHom q d, formsIncl_descForms,
      formsIncl_descForms_assoc, formsIncl_tensorFormsHom])

/-- Squares of maps into forms compose. -/
theorem formsSquare_comp (h₁ : p ≫ ψ' = ψ ≫ (tensorFormsHom q).app d)
    (h₂ : q ≫ φ' = φ ≫ (tensorFormsHom r).app d) :
    p ≫ ψ' ≫ descForms φ' ((formsIncl C').app d) =
      (ψ ≫ descForms φ ((formsIncl C).app d)) ≫ (tensorFormsHom r).app d := by
  rw [reassoc_of% h₁, tensorFormsHom_descForms h₂, Category.assoc]

/-- Squares of maps into forms are natural in the simplices. -/
theorem formsSquare_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (h : p ≫ ψ' = ψ ≫ (tensorFormsHom q).app d) :
    p ≫ ψ' ≫ (tensorForms B').map θ =
      (ψ ≫ (tensorForms B).map θ) ≫ (tensorFormsHom q).app d' := by
  rw [reassoc_of% h, Category.assoc, (tensorFormsHom q).naturality θ]

/-- The constants form squares. -/
theorem formsSquare_constants (p : A ⟶ A') (d : SimplexCategoryᵒᵖ) :
    p ≫ constants A' d = constants A d ≫ (tensorFormsHom p).app d :=
  (constants_tensorFormsHom p d).symm

end Squares

/-- A family of diagrams from maps into forms at the vertices of the shape, natural in the
arrows, in the simplices, and compatible with constants and composition. -/
def FormsFamily.ofVertices {J : Type} [SmallCategory J]
    (obj : (semifreeAlgebras k).Obj → J ⥤ CommDGAlgCat.{u} k)
    (vertex : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ},
      (R.1 ⟶ (tensorForms S.1).obj d) → ∀ j,
        (obj R).obj j ⟶ (tensorForms ((obj S).obj j)).obj d)
    (natural : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
      (ψ : R.1 ⟶ (tensorForms S.1).obj d) {i j : J} (f : i ⟶ j),
        (obj R).map f ≫ vertex ψ j = vertex ψ i ≫ (tensorFormsHom ((obj S).map f)).app d)
    (vertex_map : ∀ {R S : (semifreeAlgebras k).Obj} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
      (ψ : R.1 ⟶ (tensorForms S.1).obj d) (j : J),
        vertex (ψ ≫ (tensorForms S.1).map θ) j = vertex ψ j ≫ (tensorForms _).map θ)
    (vertex_constants : ∀ (R : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) (j : J),
      vertex (constants R.1 d) j = constants ((obj R).obj j) d)
    (vertex_comp : ∀ {R S T : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
      (ψ : R.1 ⟶ (tensorForms S.1).obj d) (φ : S.1 ⟶ (tensorForms T.1).obj d) (j : J),
        vertex (ψ ≫ descForms φ ((formsIncl T.1).app d)) j =
          vertex ψ j ≫ descForms (vertex φ j) ((formsIncl ((obj T).obj j)).app d)) :
    FormsFamily k J where
  obj := obj
  app {R S d} ψ {j l} f := vertex ψ j ≫ (tensorFormsHom ((obj S).map f)).app d
  app_map θ ψ _ _ f := by
    rw [vertex_map, Category.assoc, Category.assoc, (tensorFormsHom _).naturality θ]
  app_constants R d _ _ f := by rw [vertex_constants, constants_tensorFormsHom]
  app_comp {R S T d} ψ φ {i j l} f g := by
    have h : (obj S).map f ≫ vertex φ j ≫ (tensorFormsHom ((obj T).map g)).app d =
        vertex φ i ≫ (tensorFormsHom ((obj T).map (f ≫ g))).app d := by
      rw [reassoc_of% natural φ f, Functor.map_comp, tensorFormsHom_comp, NatTrans.comp_app]
    rw [vertex_comp, Category.assoc, Category.assoc, tensorFormsHom_descForms h]

section Quotients

variable {A B C : CommDGAlgCat.{u} k} {I : TwoSidedIdeal A.obj.carrier}
  {J : TwoSidedIdeal B.obj.carrier} {K : TwoSidedIdeal C.obj.carrier}
  (hI : DGQuotient.IsDGIdeal A.obj I) (hJ : DGQuotient.IsDGIdeal B.obj J) {d : SimplexCategoryᵒᵖ}
  (ψ : A ⟶ (tensorForms B).obj d)
  (hψ : ∀ x ∈ I,
    (ψ ≫ (tensorFormsHom (DGQuotient.commQuotientMap hJ)).app d).hom.toAlgHom x = 0)

/-- The map into forms on quotients of a map that carries the one ideal into the other. -/
def quotientForms :
    DGQuotient.commQuotient hI ⟶ (tensorForms (DGQuotient.commQuotient hJ)).obj d :=
  DGQuotient.desc hI _ hψ

/-- The map on quotients commutes with the maps to the quotients. -/
@[reassoc]
theorem commQuotientMap_quotientForms :
    DGQuotient.commQuotientMap hI ≫ quotientForms hI hJ ψ hψ =
      ψ ≫ (tensorFormsHom (DGQuotient.commQuotientMap hJ)).app d :=
  DGQuotient.commQuotientMap_desc _ _

/-- The maps on quotients are natural in the simplices. -/
theorem quotientForms_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (hψ') :
    quotientForms hI hJ (ψ ≫ (tensorForms B).map θ) hψ' =
      quotientForms hI hJ ψ hψ ≫ (tensorForms _).map θ :=
  DGQuotient.hom_ext ((commQuotientMap_quotientForms _ _ _ _).trans
    (formsSquare_map θ (commQuotientMap_quotientForms _ _ _ _)).symm)

/-- On the constants the map on quotients is that of constants. -/
theorem quotientForms_constants (d : SimplexCategoryᵒᵖ) (hc) :
    quotientForms hI hI (constants A d) hc = constants (DGQuotient.commQuotient hI) d :=
  DGQuotient.hom_ext ((commQuotientMap_quotientForms _ _ _ _).trans
    (formsSquare_constants _ d).symm)

/-- The maps on quotients compose. -/
theorem quotientForms_comp (hK : DGQuotient.IsDGIdeal C.obj K) (φ : B ⟶ (tensorForms C).obj d)
    (hφ) (hc) :
    quotientForms hI hK (ψ ≫ descForms φ ((formsIncl C).app d)) hc =
      quotientForms hI hJ ψ hψ ≫
        descForms (quotientForms hJ hK φ hφ) ((formsIncl _).app d) :=
  DGQuotient.hom_ext ((commQuotientMap_quotientForms _ _ _ _).trans
    (formsSquare_comp (commQuotientMap_quotientForms _ _ _ _)
      (commQuotientMap_quotientForms _ _ _ _)).symm)

end Quotients

section Degrees

variable {A B T U : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ}

/-- Forms with coefficients in an algebra that vanishes above a degree vanish above it. -/
theorem eq_zero_of_mem_tensorForms_deg {n : ℤ}
    (hT : ∀ i, n < i → ∀ t ∈ T.obj.deg i, t = 0) {i : ℤ} (hi : n < i)
    {x : ((tensorForms T).obj d).obj.carrier} (hx : x ∈ ((tensorForms T).obj d).obj.deg i) :
    x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy]; exact add_zero _
  | smul c x _ hx => rw [hx]; exact smul_zero c
  | mem x hx =>
    obtain ⟨p, q, a, b, rfl, ha, hb, rfl⟩ := hx
    rcases le_or_gt q 0 with hq | hq
    · rw [hT p (by omega) a ha]
      exact zero_tm b
    · have hb' : b = 0 := (Submodule.mem_bot k).1
        ((PolynomialForm.deg_of_pos (k := k) (m := d.unop.len) hq) ▸ hb)
      rw [hb']
      exact tm_zero a

/-- A map into an algebra that vanishes above degree `n` kills the kernel of the stage `n`. -/
theorem eq_zero_of_mem_postnikovIdeal (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ)
    (hU : ∀ i, (n : ℤ) < i → ∀ z ∈ U.obj.deg i, z = 0) (g : A ⟶ U) {x : A.obj.carrier}
    (hx : x ∈ postnikovIdeal hA n) : g.hom.toAlgHom x = 0 := by
  classical
  rw [← sum_support_decompose A.obj.deg x, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := DGQuotient.component_mem_of_mem_homogeneousIdeal (postnikovDeg_le n) hx i
  rcases lt_trichotomy i (n : ℤ) with hi | rfl | hi
  · rw [eq_zero_of_mem_postnikovDeg hi h, map_zero]
  · rw [postnikovDeg_self] at h
    obtain ⟨w, hw, e⟩ := h
    rw [← e, g.hom.map_d, hU _ (by omega) _ (g.hom.map_mem hw), map_zero]
  · rw [postnikovDeg_of_lt hi] at h
    exact hU i hi _ (g.hom.map_mem h)

variable (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥)
  (ψ : A ⟶ (tensorForms B).obj d) (n : ℕ)

/-- A map into forms followed by the map to a stage kills the kernel of the stage. -/
theorem tensorFormsHom_postnikovMap_eq_zero :
    ∀ x ∈ postnikovIdeal hA n,
      (ψ ≫ (tensorFormsHom (postnikovMap hB n)).app d).hom.toAlgHom x = 0 := fun _ hx =>
  eq_zero_of_mem_postnikovIdeal hA n
    (fun _ hi _ hz => eq_zero_of_mem_tensorForms_deg
      (fun _ hj _ ht => eq_zero_of_lt_deg hB hj ht) hi hz)
    (ψ ≫ (tensorFormsHom (postnikovMap hB n)).app d) hx

/-- The map of the stages `n` given by a map into forms. -/
def stageForms : postnikov hA n ⟶ (tensorForms (postnikov hB n)).obj d :=
  quotientForms (isDGIdeal_postnikovIdeal hA n) (isDGIdeal_postnikovIdeal hB n) ψ
    (tensorFormsHom_postnikovMap_eq_zero hA hB ψ n)

/-- The maps of stages commute with the maps from the algebras. -/
@[reassoc]
theorem postnikovMap_stageForms :
    postnikovMap hA n ≫ stageForms hA hB ψ n =
      ψ ≫ (tensorFormsHom (postnikovMap hB n)).app d :=
  commQuotientMap_quotientForms _ _ _ _

/-- The maps of stages are natural in the simplices. -/
theorem stageForms_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    stageForms hA hB (ψ ≫ (tensorForms B).map θ) n =
      stageForms hA hB ψ n ≫ (tensorForms _).map θ :=
  quotientForms_map _ _ _ _ θ _

/-- The maps of stages of constants are constants. -/
theorem stageForms_constants (d : SimplexCategoryᵒᵖ) :
    stageForms hA hA (constants A d) n = constants (postnikov hA n) d :=
  quotientForms_constants _ d _

/-- The maps of stages compose. -/
theorem stageForms_comp {C : CommDGAlgCat.{u} k} (hC : ∀ i < 0, C.obj.deg i = ⊥)
    (φ : B ⟶ (tensorForms C).obj d) :
    stageForms hA hC (ψ ≫ descForms φ ((formsIncl C).app d)) n =
      stageForms hA hB ψ n ≫ descForms (stageForms hB hC φ n) ((formsIncl _).app d) :=
  quotientForms_comp _ _ _ _ _ φ _ _

end Degrees

/-- A semifree algebra as an object of the category of semifree algebras and strict maps. -/
abbrev toStrictSemifree (R : (semifreeAlgebras k).Obj) : StrictSemifree k :=
  ⟨R.1, R.2⟩

section Tower

variable {R S T : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}

/-- The maps of a tower with its apex given by a map into forms. -/
def towerFormsVertex (ψ : R.1 ⟶ (tensorForms S.1).obj d) : ∀ x,
    (towerCones.obj (toStrictSemifree R)).obj x ⟶
      (tensorForms ((towerCones.obj (toStrictSemifree S)).obj x)).obj d
  | WithInitial.star => ψ
  | WithInitial.of j =>
    stageForms (toStrictSemifree R).deg_eq_bot (toStrictSemifree S).deg_eq_bot ψ j.unop

/-- The maps of a tower are natural. -/
theorem towerFormsVertex_natural (ψ : R.1 ⟶ (tensorForms S.1).obj d) {x y : WithInitial ℕᵒᵖ}
    (f : x ⟶ y) :
    (towerCones.obj (toStrictSemifree R)).map f ≫ towerFormsVertex ψ y =
      towerFormsVertex ψ x ≫
        (tensorFormsHom ((towerCones.obj (toStrictSemifree S)).map f)).app d := by
  match x, y, f with
  | WithInitial.star, WithInitial.star, _ =>
    show 𝟙 _ ≫ ψ = ψ ≫ (tensorFormsHom (𝟙 _)).app d
    rw [Category.id_comp, tensorFormsHom_id]
    exact (Category.comp_id ψ).symm
  | WithInitial.star, WithInitial.of j, _ => exact postnikovMap_stageForms _ _ ψ j.unop
  | WithInitial.of i, WithInitial.of j, f =>
    let hR := (toStrictSemifree R).deg_eq_bot
    let hS := (toStrictSemifree S).deg_eq_bot
    refine DGQuotient.hom_ext ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ stageForms hR hS ψ j.unop)
      ((postnikovCone hR).w (WithInitial.down f))).trans ?_)
    refine (postnikovMap_stageForms hR hS ψ j.unop).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ _) (postnikovMap_stageForms hR hS ψ i.unop)).symm.trans
      (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (ψ ≫ ·) ?_
    exact (congrArg (fun a => (tensorFormsHom a).app d)
      ((postnikovCone hS).w (WithInitial.down f)).symm).trans
        (NatTrans.congr_app (tensorFormsHom_comp (postnikovMap hS i.unop)
          ((Functor.ofOpSequence (postnikovStep hS)).map (WithInitial.down f))) d)

end Tower

variable (k) in
/-- The Postnikov towers of semifree algebras with their apexes, as a family functorial in maps
into forms. -/
def postnikovTowerForms : FormsFamily k (WithInitial ℕᵒᵖ) :=
  FormsFamily.ofVertices (fun R => towerCones.obj (toStrictSemifree R))
    (fun {_ _ _} ψ => towerFormsVertex ψ)
    (fun {_ _ _} ψ {_ _} f => towerFormsVertex_natural ψ f)
    (fun {_ _ _ _} θ ψ x => match x with
      | WithInitial.star => rfl
      | WithInitial.of _ => stageForms_map _ _ ψ _ θ)
    (fun _ d x => match x with
      | WithInitial.star => rfl
      | WithInitial.of _ => stageForms_constants _ _ d)
    (fun {_ _ _ _} ψ φ x => match x with
      | WithInitial.star => rfl
      | WithInitial.of _ => stageForms_comp _ _ ψ _ _ φ)

end DerivedGeometry

end
