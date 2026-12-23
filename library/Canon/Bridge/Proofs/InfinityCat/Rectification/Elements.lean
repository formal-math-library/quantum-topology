/-
Simplices with slice sections, between the total space and the relative nerve.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Value
import Canon.Other.Proofs.HigherCategory.Quasicategory.RelativeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Simplices with slice sections

A simplex of `elements p` is a simplex of the nerve of `I` with a slice section on the arrows out
of its vertices.  Its value at the identities is a simplex of the total space, and for a
coCartesian fibration this map to the total space is a trivial fibration.  Its values on the
arrows out of the last vertices of its initial segments form a simplex of the relative nerve of
the rectified diagram.

## Main results

* `InfinityCat.Rectification.elements`, `elementsToTotal`, `elementsToRelativeNerve`.
* `InfinityCat.Rectification.rlp_elementsToTotal`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I}

variable (p) in
/-- A simplex of the nerve of `I` with a slice section over it. -/
structure SectionSimplex (k : ℕ) where
  /-- The chain in `I`. -/
  base : ComposableArrows I k
  /-- The slice section. -/
  sect : (arrOver (SSet.yonedaEquiv.symm base : (Δ[k] : SSet.{u}) ⟶ nerve I) : SSet.{u}) ⟶ C
  isSection : IsSliceSection p (SSet.yonedaEquiv.symm base) sect

/-- Simplices with slice sections are determined by the chain and the values. -/
theorem SectionSimplex.ext' {k : ℕ} {s t : SectionSimplex p k} (h : s.base = t.base)
    (h' : ∀ Δ (z : ((Δ[k] : SSet.{u}) ⊗ nerve (Arrow I)).obj Δ) (hs ht),
      s.sect.app Δ ⟨z, hs⟩ = t.sect.app Δ ⟨z, ht⟩) : s = t := by
  obtain ⟨b, f, hf⟩ := s
  obtain ⟨b', f', hf'⟩ := t
  obtain rfl : b = b' := h
  obtain rfl : f = f' :=
    NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ h' Δ z.1 z.2 z.2)
  rfl

/-- A restricted simplex is classified by the composite. -/
theorem stdSimplex_map_yonedaEquiv_symm {X : SSet.{u}} {m m' : SimplexCategory} (g : m' ⟶ m)
    (x : X.obj (op m)) :
    SSet.stdSimplex.map g ≫ SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm (X.map g.op x) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun β ↦
    X.map_comp_apply g.op (stdSimplex.objEquiv β).op x)

/-- Restriction of a simplex with a slice section. -/
def SectionSimplex.pull {k k' : ℕ} (g : (⦋k'⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (s : SectionSimplex p k) : SectionSimplex p k' where
  base := (nerve I).map g.op s.base
  sect := arrMap (SSet.stdSimplex.map g)
    (stdSimplex_map_yonedaEquiv_symm (X := nerve I) g s.base) ≫ s.sect
  isSection := s.isSection.arrMap _

/-- Restriction along the identity changes nothing. -/
theorem SectionSimplex.pull_id {k : ℕ} (s : SectionSimplex p k) :
    s.pull (𝟙 ⦋k⦌) = s := by
  refine SectionSimplex.ext' rfl fun Δ z hs ht ↦ ?_
  refine congrArg (s.sect.app Δ) (Subtype.ext (Prod.ext ?_ rfl))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id ⦋k⦌) Δ) z.1

/-- Restrictions compose. -/
theorem SectionSimplex.pull_comp {k k' k'' : ℕ} (g : (⦋k'⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (h : (⦋k''⦌ : SimplexCategory) ⟶ ⦋k'⦌) (s : SectionSimplex p k) :
    s.pull (h ≫ g) = (s.pull g).pull h := by
  refine SectionSimplex.ext' rfl fun Δ z hs ht ↦ ?_
  refine congrArg (s.sect.app Δ) (Subtype.ext (Prod.ext ?_ rfl))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_comp h g) Δ) z.1

variable (p) in
/-- The simplicial set of simplices with slice sections. -/
def elements : SSet.{u} where
  obj m := SectionSimplex p m.unop.len
  map g := ↾fun s ↦ s.pull g.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun s ↦ s.pull_id
  map_comp g h := ConcreteCategory.hom_ext _ _ fun s ↦ s.pull_comp g.unop h.unop

variable (p) in
/-- The chain of a simplex with a slice section. -/
def elementsBase : elements p ⟶ nerve I where
  app _ := ↾fun s ↦ s.base

/-- The generic simplex lies in the arrows when the arrows start at the chain. -/
theorem generic_mem {Δ : SimplexCategoryᵒᵖ} (b : ComposableArrows I Δ.unop.len)
    {c : (nerve (Arrow I)).obj Δ} (h : b = (srcNerve I).app Δ c) :
    ((genericSimplex Δ, c) : (SSet.stdSimplex.obj Δ.unop ⊗ nerve (Arrow I) : SSet.{u}).obj Δ) ∈
      (arrOver (SSet.yonedaEquiv.symm b : SSet.stdSimplex.obj Δ.unop ⟶ nerve I)).obj Δ :=
  Eq.trans (show (nerve I).map (𝟙 Δ) b = b from (nerve I).map_id_apply Δ b) h

/-- The value of a simplex with a slice section at the identities. -/
def SectionSimplex.value {k : ℕ} (s : SectionSimplex p k) : C _⦋k⦌ :=
  s.sect.app (op ⦋k⦌) ⟨(genericSimplex (op ⦋k⦌), (nerveMap (idArrow I)).app _ s.base),
    generic_mem (Δ := op ⦋k⦌) s.base rfl⟩

/-- Values at the identities commute with restriction. -/
theorem SectionSimplex.value_pull {k k' : ℕ} (g : (⦋k'⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (s : SectionSimplex p k) : (s.pull g).value = C.map g.op s.value := by
  refine Eq.trans ?_ (NatTrans.naturality_apply s.sect g.op _)
  refine congrArg (s.sect.app (op ⦋k'⦌)) (Subtype.ext (Prod.ext ?_ rfl))
  exact stdSimplex.objEquiv.injective ((Category.id_comp g).trans (Category.comp_id g).symm)

/-- The value at the identities lies over the chain. -/
theorem SectionSimplex.app_value {k : ℕ} (s : SectionSimplex p k) :
    p.app _ s.value = s.base :=
  ConcreteCategory.congr_hom (NatTrans.congr_app s.isSection.1 (op ⦋k⦌))
    ⟨(genericSimplex (op ⦋k⦌), (nerveMap (idArrow I)).app _ s.base),
      generic_mem (Δ := op ⦋k⦌) s.base rfl⟩

variable (p) in
/-- The value at the identities. -/
def elementsToTotal : elements p ⟶ C where
  app _ := ↾fun s ↦ s.value
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun s ↦ s.value_pull g.unop

/-- The value at the identities lies over the chain. -/
theorem elementsToTotal_comp : elementsToTotal p ≫ p = elementsBase p :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ s.app_value)

/-- The value of the map classifying a simplex with a slice section. -/
theorem yonedaEquiv_symm_elementsToTotal {k : ℕ} (y : SectionSimplex p k) :
    SSet.yonedaEquiv.symm (y : (elements p).obj (op ⦋k⦌)) ≫ elementsToTotal p =
      SSet.yonedaEquiv.symm y.value :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun β ↦
    y.value_pull (stdSimplex.objEquiv β))

/-- Equal simplices with slice sections take equal values. -/
theorem sect_congr {k : ℕ} {x y : SectionSimplex p k} (e : x = y) {Δ : SimplexCategoryᵒᵖ}
    (z : ((Δ[k] : SSet.{u}) ⊗ nerve (Arrow I)).obj Δ) (h) (h') :
    x.sect.app Δ ⟨z, h⟩ = y.sect.app Δ ⟨z, h'⟩ := by
  subst e
  rfl

/-- The value of a slice section at a simplex is that of the restricted one at the generic
simplex. -/
theorem sect_app_eq {m Δ : SimplexCategoryᵒᵖ} (x : (elements p).obj m) (f : m ⟶ Δ)
    (c : (nerve (Arrow I)).obj Δ)
    (h : ((stdSimplex.objEquiv.symm f.unop, c) :
      (SSet.stdSimplex.obj m.unop ⊗ nerve (Arrow I) : SSet.{u}).obj Δ) ∈
      (arrOver (SSet.yonedaEquiv.symm x.base)).obj Δ) (h') :
    x.sect.app Δ ⟨(stdSimplex.objEquiv.symm f.unop, c), h⟩ =
      ((elements p).map f x).sect.app Δ ⟨(genericSimplex Δ, c), h'⟩ := by
  refine congrArg (x.sect.app Δ) (Subtype.ext (Prod.ext ?_ rfl))
  exact stdSimplex.objEquiv.injective (Category.id_comp f.unop).symm

/-- The arrows over the glued base start at the chains of the glued simplices. -/
theorem glue_base {k : ℕ} {A : (Δ[k] : SSet.{u}).Subcomplex} {g : (A : SSet.{u}) ⟶ elements p}
    {σ : (Δ[k] : SSet.{u}) ⟶ nerve I} (hg : g ≫ elementsBase p = A.ι ≫ σ)
    {Δ : SimplexCategoryᵒᵖ} (z : (arrOver (A.ι ≫ σ) : SSet.{u}).obj Δ) :
    (g.app Δ z.1.1).base = (srcNerve I).app Δ z.1.2 := by
  have h : (A.ι ≫ σ).app Δ z.1.1 = (srcNerve I).app Δ z.1.2 := z.2
  obtain ⟨⟨x, c⟩, hz⟩ := z
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg Δ) x).trans h

/-- The chains of glued simplices are those of the given map. -/
theorem glue_app {k : ℕ} {A : (Δ[k] : SSet.{u}).Subcomplex} {g : (A : SSet.{u}) ⟶ elements p}
    {σ : (Δ[k] : SSet.{u}) ⟶ nerve I} (hg : g ≫ elementsBase p = A.ι ≫ σ)
    {Δ : SimplexCategoryᵒᵖ} (x : (A : SSet.{u}).obj Δ) : (g.app Δ x).base = σ.app Δ x.1 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hg Δ) x
  exact h

/-- A map out of a simplex at a simplex of it. -/
theorem map_yonedaEquiv {X : SSet.{u}} {k : ℕ} (τ : (Δ[k] : SSet.{u}) ⟶ X)
    {Δ : SimplexCategoryᵒᵖ} (β : (Δ[k] : SSet.{u}).obj Δ) :
    X.map (stdSimplex.objEquiv β).op (SSet.yonedaEquiv τ) = τ.app Δ β :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (SSet.yonedaEquiv.symm_apply_apply τ) Δ) β

/-- The slice section of a map from a subcomplex of a simplex into the simplices with slice
sections. -/
def glueSection {k : ℕ} {A : (Δ[k] : SSet.{u}).Subcomplex} (g : (A : SSet.{u}) ⟶ elements p)
    {σ : (Δ[k] : SSet.{u}) ⟶ nerve I} (hg : g ≫ elementsBase p = A.ι ≫ σ) :
    (arrOver (A.ι ≫ σ) : SSet.{u}) ⟶ C where
  app Δ := ↾fun z ↦ (g.app Δ z.1.1).sect.app Δ ⟨(genericSimplex Δ, z.1.2),
    generic_mem _ (glue_base hg z)⟩
  naturality Δ Δ' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans ?_ (NatTrans.naturality_apply (g.app Δ z.1.1).sect f _)
    have hb : ((elements p).map f (g.app Δ z.1.1)).base =
        (srcNerve I).app Δ' ((nerve (Arrow I)).map f z.1.2) :=
      (congrArg ((nerve I).map f) (glue_base hg z)).trans
        (NatTrans.naturality_apply (srcNerve I) f z.1.2).symm
    refine (sect_congr (NatTrans.naturality_apply g f z.1.1) _ _
      (generic_mem (Δ := Δ') _ hb)).trans ?_
    refine congrArg ((g.app Δ z.1.1).sect.app Δ') (Subtype.ext (Prod.ext ?_ rfl))
    exact stdSimplex.objEquiv.injective
      ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)

/-- The glued map is a slice section. -/
theorem isSliceSection_glueSection {k : ℕ} {A : (Δ[k] : SSet.{u}).Subcomplex}
    (g : (A : SSet.{u}) ⟶ elements p) {σ : (Δ[k] : SSet.{u}) ⟶ nerve I}
    (hg : g ≫ elementsBase p = A.ι ≫ σ) : IsSliceSection p (A.ι ≫ σ) (glueSection g hg) := by
  refine ⟨NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (g.app Δ z.1.1).isSection.1 Δ) _),
    fun e he => ?_⟩
  obtain ⟨v, hv⟩ := he
  have hdeg : g.app _ e.1.1 = (elements p).map (SimplexCategory.σ (0 : Fin 1)).op (g.app _ v) :=
    (congrArg (g.app _) (show e.1.1 = (A : SSet.{u}).σ 0 v from hv)).trans
      (NatTrans.naturality_apply g (SimplexCategory.σ (0 : Fin 1)).op v)
  have hb : ((elements p).map (SimplexCategory.σ (0 : Fin 1)).op (g.app _ v)).base =
      (srcNerve I).app _ e.1.2 :=
    (congrArg SectionSimplex.base hdeg).symm.trans
      (glue_base hg e)
  show IsCoCartesianEdge p ((g.app _ e.1.1).sect.app _ ⟨_, _⟩)
  rw [sect_congr hdeg _ _ (generic_mem _ hb),
    ← sect_app_eq (g.app _ v) (SimplexCategory.σ (0 : Fin 1)).op e.1.2 hb]
  exact (g.app _ v).isSection.2 _ ⟨stdSimplex.objEquiv.symm (𝟙 ⦋0⦌),
    stdSimplex.objEquiv.injective (Category.comp_id _).symm⟩

/-- The value at the identities is a trivial fibration. -/
theorem rlp_elementsToTotal (hp : IsCoCartesianFibration p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (elementsToTotal p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  refine ⟨fun {g t} sq => ?_⟩
  have hg : g ≫ elementsBase p = (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ t ≫ p := by
    rw [← elementsToTotal_comp, ← Category.assoc, sq.w, Category.assoc]
  have hc : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ t =
      diag ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ t ≫ p) ≫ glueSection g hg := by
    refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w Δ) x).symm.trans ?_
    refine congrArg ((g.app Δ x).sect.app Δ) (Subtype.ext (Prod.ext rfl ?_))
    exact congrArg ((nerveMap (idArrow I)).app Δ) (glue_app hg x)
  obtain ⟨s, hs, hsA, hst⟩ :=
    exists_sliceSection hp ∂Δ[k] _ (isSliceSection_glueSection g hg) t rfl hc
  have hw : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (t ≫ p)) = t ≫ p :=
    SSet.yonedaEquiv.symm_apply_apply _
  let y : SectionSimplex p k :=
    { base := SSet.yonedaEquiv (t ≫ p)
      sect := arrMap (𝟙 _) ((Category.id_comp (t ≫ p)).trans hw.symm) ≫ s
      isSection := hs.arrMap _ }
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (y : (elements p).obj (op ⦋k⦌)), ?_, ?_⟩⟩⟩
  · refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    have hb : (y.pull (stdSimplex.objEquiv x.1)).base = (g.app Δ x).base :=
      (map_yonedaEquiv (t ≫ p) x.1).trans (glue_app hg x).symm
    refine SectionSimplex.ext' hb fun Δ' z hz hz' ↦ ?_
    obtain ⟨β, c⟩ := z
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective β
    have hm : (srcNerve I).app Δ' c =
        ((elements p).map f.op (g.app Δ x)).base := Eq.symm hz'
    have hg' : g.app Δ' ((∂Δ[k] : SSet.{u}).map f.op x) = (elements p).map f.op (g.app Δ x) :=
      NatTrans.naturality_apply g f.op x
    have hzA : (((∂Δ[k] : SSet.{u}).map f.op x, c) :
        ((∂Δ[k] : SSet.{u}) ⊗ nerve (Arrow I)).obj Δ') ∈
          (arrOver ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ t ≫ p)).obj Δ' :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg Δ') _).symm.trans
        ((congrArg SectionSimplex.base hg').trans hm.symm)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hsA Δ')
      ⟨((∂Δ[k] : SSet.{u}).map f.op x, c), hzA⟩).trans ?_
    exact (sect_congr hg' _ _ (generic_mem (Δ := Δ') _ hm.symm)).trans
      (sect_app_eq (g.app Δ x) f.op c hz' (generic_mem (Δ := Δ') _ hm.symm)).symm
  · have hv : y.value = SSet.yonedaEquiv t := by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hst (op ⦋k⦌))
        (genericSimplex (op ⦋k⦌)))
      refine congrArg (s.app (op ⦋k⦌)) (Subtype.ext (Prod.ext rfl ?_))
      exact congrArg ((nerveMap (idArrow I)).app (op ⦋k⦌)) rfl
    exact (yonedaEquiv_symm_elementsToTotal y).trans ((congrArg SSet.yonedaEquiv.symm hv).trans
      (SSet.yonedaEquiv.symm_apply_apply t))

/-- The chain of arrows out of an initial segment of a chain through its last vertex. -/
def pushChain {k d : ℕ} (b : ComposableArrows I k) (j : Fin (k + 1))
    (r : Fin (d + 1) →o Fin (k + 1)) (hr : ∀ l, r l ≤ j)
    (c : ComposableArrows (Under (b.obj j)) d) : ComposableArrows (Arrow I) d where
  obj l := Arrow.mk (b.map (homOfLE (hr l)) ≫ (c.obj l).hom)
  map {l l'} g := Arrow.homMk (b.map (homOfLE (r.monotone (leOfHom g)))) (c.map g).right (by
    show b.map _ ≫ b.map (homOfLE (hr l')) ≫ (c.obj l').hom =
      (b.map (homOfLE (hr l)) ≫ (c.obj l).hom) ≫ (c.map g).right
    rw [Category.assoc, Under.w, ← Category.assoc, ← b.map_comp]
    rfl)
  map_id l := Arrow.hom_ext _ _ (b.map_id _) (congrArg (fun φ => φ.right) (c.map_id l))
  map_comp g h := Arrow.hom_ext _ _ (b.map_comp (homOfLE (r.monotone (leOfHom g)))
    (homOfLE (r.monotone (leOfHom h)))) (congrArg (fun φ => φ.right) (c.map_comp g h))

/-- The values of a slice section on the arrows out of a vertex of its chain. -/
def pushMap {k : ℕ} (b : ComposableArrows I k) (j : Fin (k + 1)) :
    (Δ[(j : ℕ)] : SSet.{u}) ⊗ nerve (Under (b.obj j)) ⟶
      (arrOver (SSet.yonedaEquiv.symm b : (Δ[k] : SSet.{u}) ⟶ nerve I) : SSet.{u}) where
  app Δ := ↾fun z ↦ ⟨((SSet.stdSimplex.map (Canon.RelativeNerve.initialSegment j)).app Δ z.1,
      pushChain b j
        (stdSimplex.objEquiv z.1 ≫ Canon.RelativeNerve.initialSegment j).toOrderHom
        (fun l => Fin.le_def.2 (Nat.lt_succ_iff.1 ((stdSimplex.objEquiv z.1).toOrderHom l).2))
        z.2), rfl⟩
  naturality _ _ _ := rfl

/-- The relative nerve of a diagram, over the nerve. -/
def relativeNerveBase (F : I ⥤ SSet.{u}) : Canon.relativeNerve F ⟶ nerve I where
  app _ := ↾fun s ↦ s.base

/-- The components of a slice section on the arrows out of the vertices of its chain. -/
def SectionSimplex.fibre {k : ℕ} (s : SectionSimplex p k) (j : Fin (k + 1)) :
    (straightenObj p (s.base.obj j)).obj (op ⦋(j : ℕ)⦌) :=
  ⟨pushMap s.base j ≫ s.sect, by rw [Category.assoc, s.isSection.1]; rfl,
    fun v e => s.isSection.2 _
      ⟨(SSet.stdSimplex.map (Canon.RelativeNerve.initialSegment j)).app _ v,
        σ_naturality_apply (SSet.stdSimplex.map (Canon.RelativeNerve.initialSegment j)) 0 v⟩⟩

/-- The source component of a transport between arrows. -/
theorem arrow_eqToHom_left {f f' : Arrow I} (h : f = f') :
    (eqToHom h).left = eqToHom (congrArg (fun t : Arrow I => t.left) h) := by
  subst h
  rfl

/-- The target component of a transport between arrows. -/
theorem arrow_eqToHom_right {f f' : Arrow I} (h : f = f') :
    (eqToHom h).right = eqToHom (congrArg (fun t : Arrow I => t.right) h) := by
  subst h
  rfl

/-- The components agree after pushing forward. -/
theorem SectionSimplex.fibre_compat {k : ℕ} (s : SectionSimplex p k) (i j : Fin (k + 1))
    (h : i ≤ j) :
    ((straighten p).map (s.base.map (homOfLE h))).app _ (s.fibre i) =
      (straightenObj p (s.base.obj j)).map (Canon.RelativeNerve.initialIncl h).op (s.fibre j) := by
  refine Subtype.ext (NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_))
  show s.sect.app Δ ((pushMap s.base i).app Δ
      (z.1, (nerveMap (Under.map (s.base.map (homOfLE h)))).app Δ z.2)) =
    s.sect.app Δ ((pushMap s.base j).app Δ
      ((SSet.stdSimplex.map (Canon.RelativeNerve.initialIncl h)).app Δ z.1, z.2))
  refine congrArg (s.sect.app Δ) (Subtype.ext (Prod.ext ?_ ?_))
  · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  refine CategoryTheory.Functor.ext (fun l ↦ ?_) fun l l' g ↦ ?_
  · exact congrArg Arrow.mk ((congrArg (· ≫ _) (s.base.map_comp _ (homOfLE h))).trans
      (Category.assoc _ _ _)).symm
  · refine Arrow.hom_ext _ _ ?_ ?_
    · refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ _ ≫ b)
        (arrow_eqToHom_left _) (arrow_eqToHom_left _)).symm
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ _ ≫ b)
        (arrow_eqToHom_right _) (arrow_eqToHom_right _)).symm
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (p) in
/-- The comparison with the relative nerve of the rectified diagram. -/
def elementsToRelativeNerve : elements p ⟶ Canon.relativeNerve (straighten p) where
  app _ := ↾fun s ↦ { base := s.base, fibre := s.fibre, compat := s.fibre_compat }
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun s ↦ by
    refine Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    refine Subtype.ext (NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_))
    exact congrArg (s.sect.app Δ) (Subtype.ext rfl)

/-- The comparison lies over the nerve. -/
theorem elementsToRelativeNerve_base :
    elementsToRelativeNerve p ≫ relativeNerveBase (straighten p) = elementsBase p :=
  rfl

end

end InfinityCat.Rectification
