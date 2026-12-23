import Canon.ClassicalLanglands.QuasiCoherentDerived.SchemeFibre
import Canon.Lemmas.ClassicalLanglands.Mukai.MonoidalPullback
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OrderedElements
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.OrderedElementsPullback
import Canon.Lemmas.FurtherNotions.KFlatTuples.Fibres

/-!
# Tests for the simplices of a family over one scheme

The simplices over a scheme are the pullback of the family to the scheme, with any number of
points.  The sets of points of schemes form a family: over a scheme and `n` points its fibre is the
ordered set of `n`-tuples of sets of points, and transport is preimage and intersection.  In it
monoidal pullback along a morphism is preimage, and monoidal pullback along the identity is the
identity alone.
-/

noncomputable section

namespace AlgebraicGeometry.Scheme.SchemeFibreSanity

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat Limits
open InfinityCat.OrderedElements (isCoCartesianEdge_iff isCoCartesianFibration_nerveMap_π)

section General

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P}

variable (q) in
/-- The simplices over a scheme lie over it. -/
theorem schemeFibre_toSchemes (X : P.FullSubcategory) :
    (schemeFibre q X).ι ≫ q ≫ operatorBase.toSchemes = SSet.const (nerveEquiv.symm (op X)) :=
  fibre_ι_comp (q ≫ operatorBase.toSchemes) _

variable (q) in
/-- `D(X)^⊗` lies over the scheme `X`. -/
theorem incl_toSchemes (X : P.FullSubcategory) :
    monoidalQCoh.incl q X ≫ q ≫ operatorBase.toSchemes = SSet.const (nerveEquiv.symm (op X)) := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (pullback.fst _ _ ≫ ·) (fibre_ι_comp (q ≫ operatorBase.toSchemes) _)).trans ?_)
  exact comp_const _ _

variable (q) in
/-- `D(X)^⊗` lies over the cut functor. -/
theorem incl_toFinPointed (X : P.FullSubcategory) :
    monoidalQCoh.incl q X ≫ q ≫ operatorBase.toFinPointed =
      monoidalQCoh.proj q X ≫ NDelta.cut 1 := by
  rw [monoidalQCoh.incl, Category.assoc]
  exact pullback.condition

/-- The identity is the monoidal pullback along the identity. -/
theorem isMonoidalPullback_id (hq : InnerFibration q) (X : P.FullSubcategory) :
    IsMonoidalPullback q (𝟙 X) (𝟙 (monoidalQCoh q X)) := by
  refine ⟨Category.id_comp _, fst _ _ ≫ monoidalQCoh.incl q X, ?_, ?_, ?_, ?_, fun k => ?_⟩
  · rw [ι₀_fst_assoc]
  · rw [ι₁_fst_assoc, Category.id_comp]
  · rw [Category.assoc, incl_toSchemes]
    refine (comp_const _ _).trans ?_
    have e : (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) (𝟙 X).op).edge =
        (nerve P.FullSubcategoryᵒᵖ).σ 0 (nerveEquiv.symm (op X)) :=
      congrArg SSet.Edge.edge (nerve.edgeMk_id (op X))
    refine (comp_const (snd (monoidalQCoh q X) Δ[1]) _).symm.trans (congrArg (snd _ _ ≫ ·) ?_)
    refine (Equiv.symm_apply_eq _).2 ?_ |>.symm
    exact e.trans (yonedaEquiv_const_edge _).symm
  · rw [Category.assoc, incl_toFinPointed]
  · rw [lift_fst_assoc, const_comp, yonedaEquiv_const_edge]
    exact isCoCartesianEdge_σ hq _

end General

variable {S : Scheme.{0}} (P : ObjectProperty (Over S))

/-- Tuples of sets of points pushed along a morphism of the base: the points all whose images lie
in the sets of their block. -/
def pushSets {a b : P.FullSubcategoryᵒᵖ × FinPtd.{1}} (φ : a ⟶ b)
    (v : Fin a.2.card → Set (ULift.{1} a.1.unop.obj.left)) :
    Fin b.2.card → Set (ULift.{1} b.1.unop.obj.left) :=
  fun j => {y | ∀ i, φ.2 i = some j → ⟨φ.1.unop.hom.left.base y.down⟩ ∈ v i}

/-- Tuples of sets of points of schemes, ordered by inclusion. -/
def subsets : P.FullSubcategoryᵒᵖ × FinPtd.{1} ⥤ PartOrd.{1} where
  obj b := PartOrd.of (Fin b.2.card → Set (ULift.{1} b.1.unop.obj.left))
  map φ := PartOrd.ofHom ⟨pushSets P φ, fun _ _ h _ _ hy i hi => h i (hy i hi)⟩
  map_id b := by
    refine PartOrd.ext fun v => funext fun j => Set.ext fun y => ?_
    exact ⟨fun h => h j rfl, fun h i hi => Option.some_injective _ hi ▸ h⟩
  map_comp {a b c} φ ψ := by
    refine PartOrd.ext fun v => funext fun k => Set.ext fun y => ⟨fun h j hj i hi => ?_, ?_⟩
    · exact h i (show (φ.2 i).bind ψ.2 = some k by rw [hi]; exact hj)
    · intro h i hi
      obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1
        (show (φ.2 i).bind ψ.2 = some k from hi)
      exact h j hk i hj

/-- The family of sets of points. -/
abbrev family : nerve (OrderedElements (subsets P)) ⟶ operatorBase P :=
  nerveMap (OrderedElements.π (subsets P))

/-- The family of sets of points is coCartesian. -/
theorem isCoCartesianFibration_family : IsCoCartesianFibration (family P) :=
  isCoCartesianFibration_nerveMap_π _

variable {P} {X Y : P.FullSubcategory}

/-- The vertex of the family given by a tuple of sets on `X`. -/
def vert (n : ℕ) (v : Fin n → Set (ULift.{1} X.obj.left)) :
    (nerve (OrderedElements (subsets P))) _⦋0⦌ :=
  nerveEquiv.symm (⟨(op X, FinPtd.of n), v⟩ : OrderedElements (subsets P))

section SchemeFibre

/-- A tuple of sets on `X` of any length lies over the scheme `X`. -/
theorem vert_mem_schemeFibre (n : ℕ) (v : Fin n → Set (ULift.{1} X.obj.left)) :
    vert n v ∈ (schemeFibre (family P) X).obj (op ⦋0⦌) := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ?_⟩
  exact ComposableArrows.ext₀ rfl

/-- A tuple of sets on another scheme does not lie over the scheme `X`. -/
theorem vert_notMem_schemeFibre (h : X ≠ Y) (n : ℕ) (v : Fin n → Set (ULift.{1} Y.obj.left)) :
    vert n v ∉ (schemeFibre (family P) X).obj (op ⦋0⦌) := fun hm => by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hm
  obtain rfl := Subsingleton.elim φ (𝟙 _)
  exact h (congrArg (fun s : ComposableArrows P.FullSubcategoryᵒᵖ 0 => (s.obj 0).unop) hφ)

/-- A vertex of the base of a family remembers its scheme and its number of points. -/
theorem operatorBase_pt (n : ℕ) :
    operatorBase.toSchemes.app (op ⦋0⦌) (operatorBase.pt X n) = nerveEquiv.symm (op X) ∧
      operatorBase.toFinPointed.app (op ⦋0⦌) (operatorBase.pt X n) = NFin.pt n :=
  ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩

/-- Over the base itself every number of points lies in the fibre over the scheme. -/
theorem pt_mem_schemeFibre_base :
    ∀ {S : Scheme.{0}} {P : ObjectProperty (Over S)} (X : P.FullSubcategory) (n : ℕ),
      operatorBase.pt X n ∈ (schemeFibre (𝟙 (operatorBase P)) X).obj (op ⦋0⦌) := fun X n => by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ?_⟩
  exact ComposableArrows.ext₀ rfl

/-- The vertices of the base are a scheme with the property and a number of points. -/
theorem exists_eq_pt :
    ∀ {S : Scheme.{0}} {P : ObjectProperty (Over S)} (v : (operatorBase P) _⦋0⦌),
      ∃ (X : P.FullSubcategory) (n : ℕ), v = operatorBase.pt X n := fun v =>
  ⟨(nerveEquiv v).1.unop, (nerveEquiv v).2.down, (nerveEquiv.symm_apply_apply v).symm⟩

/-- The simplices over a scheme are the pullback of the family to the scheme: a map to the family
factors through them, and then uniquely, exactly when it lies over the scheme. -/
theorem existsUnique_lift_schemeFibre_iff :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E K : SSet.{u + 1}} (q : E ⟶ operatorBase P)
      (X : P.FullSubcategory) (f : K ⟶ E),
      (∃! g : K ⟶ (schemeFibre q X : SSet.{u + 1}), g ≫ (schemeFibre q X).ι = f) ↔
        f ≫ q ≫ operatorBase.toSchemes = SSet.const (nerveEquiv.symm (op X)) :=
  fun _ _ f => FurtherNotions.KFlatTuples.existsUnique_fibre_iff _ _ f

/-- A simplex of any dimension lies over a scheme exactly when the chain of schemes below it is
constant. -/
theorem mem_schemeFibre_iff :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}} (q : E ⟶ operatorBase P)
      (X : P.FullSubcategory) {n : ℕ} (x : E _⦋n⦌),
      x ∈ (schemeFibre q X).obj (op ⦋n⦌) ↔
        (q.app (op ⦋n⦌) x : ComposableArrows (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) n) ⋙
          CategoryTheory.Prod.fst _ _ = (Functor.const _).obj (op X) :=
  fun _ _ _ x => FurtherNotions.KFlatTuples.mem_fibre_nerve_iff _ _ x

/-- An edge between two vertices over a scheme lies over the scheme exactly when its morphism of
schemes is the identity. -/
theorem edge_mem_schemeFibre_iff :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)} {X : P.FullSubcategory} (f : X ⟶ X) {m n : ℕ}
      (α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n),
      (operatorBase.edge f α).edge ∈ (schemeFibre (𝟙 (operatorBase P)) X).obj (op ⦋1⦌) ↔
        f = 𝟙 X := by
  intro S P X f m n α
  refine (mem_schemeFibre_iff _ _ _).trans ⟨fun h => ?_, ?_⟩
  · have h' := Functor.congr_hom h (homOfLE (Fin.zero_le 1))
    exact Quiver.Hom.op_inj (h'.trans ((Category.id_comp _).trans (Category.id_comp _)))
  · rintro rfl
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- In a family of derived categories, a multilinear map from a tuple of complexes on `X` to a
tuple of complexes on `X` lies over `X` exactly when it is over the identity of `X`. -/
theorem app_mem_schemeFibre_iff :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
      {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}, IsDerivedQCohFamily P L q →
      ∀ (X : P.FullSubcategory) {m n : ℕ}
        {K : Fin m → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
        {M : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
        (f : (⟨X, m, K⟩ : KFlatTuple P) ⟶ ⟨X, n, M⟩),
        L.app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈ (schemeFibre q X).obj (op ⦋1⦌) ↔
          f.base = 𝟙 X.obj := by
  intro S P E L q hq X m n K M f
  have h : q.app (op ⦋1⦌) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (nerveMap KFlatTuple.proj.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    congrArg (fun t => t.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hq.comp_proj
  refine (FurtherNotions.KFlatTuples.mem_fibre_nerve_iff _ _ _).trans (Iff.trans ?_
    ((FurtherNotions.KFlatTuples.mem_fibre_nerve_iff _ _ _).symm.trans
      (FurtherNotions.KFlatTuples.mk₁_mem_kFlatFibre_iff f)))
  exact Eq.congr_left (congrArg (operatorBase.toSchemes.app (op ⦋1⦌)) h)

end SchemeFibre

section MonoidalPullback

/-- The end of a coCartesian edge over a morphism of the base is the pushed tuple. -/
theorem δ_zero_eq_of_isCoCartesianEdge {b b' : P.FullSubcategoryᵒᵖ × FinPtd.{1}}
    {v : (subsets P).obj b} {e : (nerve (OrderedElements (subsets P))) _⦋1⦌}
    (he : IsCoCartesianEdge (family P) e)
    (h₁ : (nerve (OrderedElements (subsets P))).δ 1 e = nerveEquiv.symm ⟨b, v⟩)
    (g : b ⟶ b') (hg : (family P).app _ e = ComposableArrows.mk₁ g) :
    (nerve (OrderedElements (subsets P))).δ 0 e = nerveEquiv.symm ⟨b', pushSets P g v⟩ := by
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : x = ⟨b, v⟩ :=
    congrArg (fun s : ComposableArrows (OrderedElements (subsets P)) 0 => s.obj 0) h₁
  obtain ⟨h, h', hφ⟩ :=
    (mk₁_eq_mk₁_iff _ _).1 ((CategoryTheory.nerveMap_app_mk₁ _ φ).symm.trans hg)
  obtain ⟨b'', w⟩ := y
  obtain rfl : b'' = b' := h'
  have key : ∀ {a c : P.FullSubcategoryᵒᵖ × FinPtd.{1}} (h₂ : a = a) (h₃ : c = c) (g₀ : a ⟶ c),
      eqToHom h₂ ≫ g₀ ≫ eqToHom h₃ = g₀ := fun _ _ g₀ => by simp
  obtain rfl : φ.1 = g := hφ.trans (key _ _ g)
  have hw := (isCoCartesianEdge_iff _ φ).1 he
  exact ComposableArrows.ext₀ (congrArg (OrderedElements.mk b'') hw.symm)

/-- The functor to the base of a family of a scheme and the cut functor. -/
abbrev sectFunctor (X : P.FullSubcategory) : (DeltaN.{1} 1)ᵒᵖ ⥤ P.FullSubcategoryᵒᵖ × FinPtd.{1} :=
  Functor.prod' ((Functor.const (DeltaN.{1} 1)ᵒᵖ).obj (op X)) (DeltaN.cut.{1} 1)

/-- It gives the map `[n] ↦ (X, n)` to the base. -/
theorem nerveMap_sectFunctor (X : P.FullSubcategory) :
    nerveMap (sectFunctor X) = operatorBase.ofScheme X := by
  refine operatorBase.hom_ext ?_ rfl
  exact (nerveMap_comp' (sectFunctor X) (CategoryTheory.Prod.fst _ _)).symm.trans
    (nerveMap_const (J := (DeltaN.{1} 1)ᵒᵖ) (op X))

/-- Monoidal pullback along the identity is the identity. -/
theorem eq_id_of_isMonoidalPullback {F : monoidalQCoh (family P) X ⟶ monoidalQCoh (family P) X}
    (hF : IsMonoidalPullback (family P) (𝟙 X) F) : F = 𝟙 _ := by
  obtain ⟨hproj, h, h₀, h₁, hs, hf, hc⟩ := hF
  refine (isPullback_monoidalQCoh (family P) X).hom_ext ?_
    (hproj.trans (Category.id_comp _).symm)
  rw [Category.id_comp]
  have hπ : (F ≫ monoidalQCoh.incl (family P) X) ≫ family P =
      monoidalQCoh.incl (family P) X ≫ family P := by
    rw [Category.assoc, (isPullback_monoidalQCoh (family P) X).w, reassoc_of% hproj]
  ext Δ k
  have hΔ := congrArg (fun φ => φ.app Δ k) hπ
  refine OrderedElements.functor_ext _ hΔ fun i => ?_
  let k₀ := (monoidalQCoh (family P) X).map (SimplexCategory.const ⦋0⦌ Δ.unop i).op k
  have hv : ∀ (φ : monoidalQCoh (family P) X ⟶ nerve (OrderedElements (subsets P))),
      (φ.app Δ k).obj i = (φ.app _ k₀).obj 0 := fun φ =>
    congrArg (fun s : ComposableArrows (OrderedElements (subsets P)) 0 => s.obj 0)
      (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ Δ.unop i).op k).symm
  refine (hv (F ≫ monoidalQCoh.incl (family P) X)).trans
    (Eq.trans ?_ (hv (monoidalQCoh.incl (family P) X)).symm)
  obtain ⟨⟨b, v⟩, hbv⟩ := nerveEquiv.symm.surjective
    ((monoidalQCoh.incl (family P) X).app _ k₀)
  let e := SSet.yonedaEquiv (lift (SSet.const k₀) (𝟙 Δ[1]) ≫ h)
  have e₁ : (nerve (OrderedElements (subsets P))).δ 1 e = nerveEquiv.symm ⟨b, v⟩ := by
    rw [δ_one_component, h₀, hbv]
  have e₀ : (nerve (OrderedElements (subsets P))).δ 0 e =
      (F ≫ monoidalQCoh.incl (family P) X).app _ k₀ := by
    rw [δ_zero_component, h₁]
  have hbase : h ≫ family P = fst _ _ ≫ monoidalQCoh.incl (family P) X ≫ family P := by
    refine operatorBase.hom_ext ?_ ?_
    · rw [Category.assoc, hs, Category.assoc, Category.assoc, incl_toSchemes]
      refine Eq.trans ?_ (comp_const (fst (monoidalQCoh (family P) X) Δ[1]) _).symm
      refine (congrArg (snd _ _ ≫ ·) ?_).trans (comp_const _ _)
      refine (Equiv.symm_apply_eq _).2 ?_
      exact (congrArg SSet.Edge.edge (nerve.edgeMk_id (op X))).trans
        (@yonedaEquiv_const_edge (nerve P.FullSubcategoryᵒᵖ) (nerveEquiv.symm (op X))).symm
    · rw [Category.assoc, hf, Category.assoc, Category.assoc, incl_toFinPointed]
  have hq : (family P).app _ e = ComposableArrows.mk₁ (𝟙 b) := by
    refine (SSet.yonedaEquiv_comp _ (family P)).symm.trans ?_
    rw [Category.assoc, hbase, lift_fst_assoc, const_comp, yonedaEquiv_const_edge,
      NatTrans.comp_app_apply, ← hbv]
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have := (δ_zero_eq_of_isCoCartesianEdge (hc k₀) e₁ (𝟙 b) hq).symm.trans e₀
  rw [show pushSets P (𝟙 b) v = v from
    congrArg (fun φ : (subsets P).obj b ⟶ (subsets P).obj b => φ v)
      ((subsets P).map_id b)] at this
  exact congrArg (fun s : ComposableArrows (OrderedElements (subsets P)) 0 => s.obj 0)
    (this.symm.trans hbv)

/-- The morphism of the base over `f` that fixes the pointed set of `x`. -/
def overArrow (f : Y ⟶ X) (x : (DeltaN.{1} 1)ᵒᵖ) : (sectFunctor X).obj x ⟶ (sectFunctor Y).obj x :=
  (f.op, 𝟙 _)

/-- `D(X)^⊗` is the nerve of the tuples of sets on `X` over `Δᵒᵖ`. -/
def monoidalIso (X : P.FullSubcategory) :
    nerve (OrderedElements (sectFunctor X ⋙ subsets P)) ≅ monoidalQCoh (family P) X :=
  (OrderedElements.isPullback_nerveMap_precomp (sectFunctor X) (subsets P)).isoIsPullback _ _
    ((nerveMap_sectFunctor X).symm ▸ isPullback_monoidalQCoh (family P) X)

/-- Preimage along `f` of tuples of sets over `Δᵒᵖ`. -/
def preimageFunctor (f : Y ⟶ X) :
    OrderedElements (sectFunctor X ⋙ subsets P) ⥤ OrderedElements (sectFunctor Y ⋙ subsets P) where
  obj z := ⟨z.base, (subsets P).map (overArrow f z.base) z.val⟩
  map {z z'} g := ⟨g.1, by
    refine le_trans (le_of_eq ?_) (((subsets P).map (overArrow f z'.base)).hom.monotone g.2)
    exact (OrderedElements.map_map_apply _ _ _ _).trans
      ((congrArg (fun φ => (subsets P).map φ z.val) (Prod.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
        (OrderedElements.map_map_apply _ _ _ _).symm)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The preimage of a set of points. -/
def preimage (f : Y ⟶ X) (U : Set (ULift.{1} X.obj.left)) : Set (ULift.{1} Y.obj.left) :=
  (fun y => ⟨f.hom.left.base y.down⟩) ⁻¹' U

/-- The functor takes each set of a tuple to its preimage. -/
theorem preimageFunctor_obj_val (f : Y ⟶ X) (z : OrderedElements (sectFunctor X ⋙ subsets P))
    (i : Fin ((sectFunctor X).obj z.base).2.card) :
    ((preimageFunctor f).obj z).val i = preimage f (z.val i) :=
  Set.ext fun _ => ⟨fun h => h i rfl, fun h _ hj => Option.some_injective _ hj ▸ h⟩

/-- A tuple maps to its preimage over `f`. -/
def toPreimage (f : Y ⟶ X) :
    OrderedElements.precomp (sectFunctor X) (subsets P) ⟶
      preimageFunctor f ⋙ OrderedElements.precomp (sectFunctor Y) (subsets P) where
  app z := ⟨overArrow f z.base, le_rfl⟩
  naturality _ _ _ := Subtype.ext (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Preimage, as a map `D(X)^⊗ ⟶ D(Y)^⊗`. -/
def monoidalPreimage (f : Y ⟶ X) : monoidalQCoh (family P) X ⟶ monoidalQCoh (family P) Y :=
  (monoidalIso X).inv ≫ nerveMap (preimageFunctor f) ≫ (monoidalIso Y).hom

/-- Over the schemes the transformation is the morphism `f`. -/
theorem transformationFunctor_toPreimage_fst (f : Y ⟶ X) :
    transformationFunctor (toPreimage f) ⋙ OrderedElements.π (subsets P) ⋙
        CategoryTheory.Prod.fst _ _ =
      CategoryTheory.Prod.fst (Fin 2) _ ⋙ ComposableArrows.mk₁ f.op := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, z⟩
    fin_cases i <;> rfl
  · rintro ⟨i, z⟩ ⟨j, w⟩ ⟨g, h⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq (Category.id_comp _)
    · exact heq_of_eq (Category.comp_id _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g) (by decide)
    · exact heq_of_eq (Category.id_comp _)

/-- Over the pointed finite sets the transformation is constant. -/
theorem transformationFunctor_toPreimage_snd (f : Y ⟶ X) :
    transformationFunctor (toPreimage f) ⋙ OrderedElements.π (subsets P) ⋙
        CategoryTheory.Prod.snd _ _ =
      CategoryTheory.Prod.snd (Fin 2) _ ⋙ OrderedElements.π (sectFunctor X ⋙ subsets P) ⋙
        DeltaN.cut.{1} 1 := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, z⟩
    fin_cases i <;> rfl
  · rintro ⟨i, z⟩ ⟨j, w⟩ ⟨g, h⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq (Category.id_comp _)
    · exact heq_of_eq ((Category.id_comp _))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g) (by decide)
    · exact heq_of_eq (Category.id_comp _)

/-- Preimage is the monoidal derived pullback. -/
theorem isMonoidalPullback_monoidalPreimage (f : Y ⟶ X) :
    IsMonoidalPullback (family P) f (monoidalPreimage f) := by
  have hincl : ∀ Z : P.FullSubcategory, (monoidalIso Z).hom ≫ monoidalQCoh.incl (family P) Z =
      nerveMap (OrderedElements.precomp (sectFunctor Z) (subsets P)) := fun Z =>
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have hproj : ∀ Z : P.FullSubcategory, (monoidalIso Z).hom ≫ monoidalQCoh.proj (family P) Z =
      nerveMap (OrderedElements.π (sectFunctor Z ⋙ subsets P)) := fun Z =>
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have hinv : ∀ Z : P.FullSubcategory, (monoidalIso Z).inv ≫
      nerveMap (OrderedElements.precomp (sectFunctor Z) (subsets P)) =
        monoidalQCoh.incl (family P) Z := fun Z => by rw [← hincl, Iso.inv_hom_id_assoc]
  refine ⟨?_, (monoidalIso X).inv ▷ Δ[1] ≫ nerveHomotopy (toPreimage f), ?_, ?_, ?_, ?_,
    fun k => ?_⟩
  · rw [monoidalPreimage, Category.assoc, Category.assoc, hproj, Iso.inv_comp_eq, hproj]
    rfl
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy, hinv]
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, monoidalPreimage, Category.assoc, Category.assoc, hincl,
      nerveMap_comp']
  · rw [Category.assoc]
    refine (congrArg ((monoidalIso X).inv ▷ Δ[1] ≫ ·) ?_).trans (whiskerRight_snd_assoc _ _ _)
    refine SSet.hom_ext fun d => ?_
    ext ⟨σ, t⟩
    exact (congrArg (fun G => (SimplexCategory.toCat.map
      (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ G) (transformationFunctor_toPreimage_fst f)).trans rfl
  · have hproj' : monoidalQCoh.proj (family P) X =
        (monoidalIso X).inv ≫ nerveMap (OrderedElements.π (sectFunctor X ⋙ subsets P)) :=
      ((congrArg ((monoidalIso X).inv ≫ ·) (hproj X)).symm.trans
        (Iso.inv_hom_id_assoc _ _)).symm
    rw [Category.assoc, hproj']
    refine Eq.trans ?_ ((whiskerRight_fst_assoc (monoidalIso X).inv Δ[1]
      (nerveMap (OrderedElements.π (sectFunctor X ⋙ subsets P)) ≫ NDelta.cut 1)).trans
      (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _).symm))
    refine congrArg ((monoidalIso X).inv ▷ Δ[1] ≫ ·) ?_
    refine SSet.hom_ext fun d => ?_
    ext ⟨σ, t⟩
    exact (congrArg (fun G => (SimplexCategory.toCat.map
      (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ G) (transformationFunctor_toPreimage_snd f)).trans rfl
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    obtain ⟨z, hz⟩ := nerveEquiv.symm.surjective ((monoidalIso X).inv.app _ k)
    rw [← hz, component_nerveHomotopy]
    exact (OrderedElements.isCoCartesianEdge_iff _ _).2 rfl

/-- Monoidal pullback is a monoidal functor. -/
theorem isMonoidalFunctor_monoidalPreimage (f : Y ⟶ X) :
    IsMonoidalFunctor (monoidalQCoh.proj (family P) X) (monoidalQCoh.proj (family P) Y)
      (monoidalPreimage f) := by
  refine ⟨(isMonoidalPullback_monoidalPreimage f).1, fun e he => ?_⟩
  let π' (Z : P.FullSubcategory) : nerve (OrderedElements (sectFunctor Z ⋙ subsets P)) ⟶
      NDelta.{1} 1 := nerveMap (OrderedElements.π (sectFunctor Z ⋙ subsets P))
  have hπ : ∀ Z : P.FullSubcategory,
      (monoidalIso Z).hom ≫ monoidalQCoh.proj (family P) Z = π' Z := fun Z =>
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have sq : ∀ Z : P.FullSubcategory, IsPullback (monoidalIso Z).hom (π' Z)
      (monoidalQCoh.proj (family P) Z) (𝟙 (NDelta.{1} 1)) := fun Z =>
    IsPullback.of_horiz_isIso ⟨(hπ Z).trans (Category.comp_id _).symm⟩
  have sq' : IsPullback (monoidalIso Y).inv (monoidalQCoh.proj (family P) Y)
      (π' Y) (𝟙 (NDelta.{1} 1)) :=
    IsPullback.of_horiz_isIso
      ⟨((Iso.inv_comp_eq _).2 (hπ Y).symm).trans (Category.comp_id _).symm⟩
  let t : ComposableArrows (OrderedElements (sectFunctor X ⋙ subsets P)) 1 :=
    (monoidalIso X).inv.app _ e
  have ht : IsCoCartesianEdge (nerveMap (OrderedElements.π (sectFunctor X ⋙ subsets P))) t :=
    IsCoCartesianEdge.of_isPullback (sq X) <| by
      rwa [← NatTrans.comp_app_apply, Iso.inv_hom_id]
  refine IsCoCartesianEdge.of_isPullback sq' ?_
  rw [monoidalPreimage, ← NatTrans.comp_app_apply, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, NatTrans.comp_app_apply]
  change IsCoCartesianEdge (nerveMap (OrderedElements.π (sectFunctor Y ⋙ subsets P)))
    (show ComposableArrows (OrderedElements (sectFunctor Y ⋙ subsets P)) 1 from t ⋙ preimageFunctor f)
  obtain ⟨z, z', g, hg⟩ : ∃ z z' g, t = ComposableArrows.mk₁ (X₀ := z) (X₁ := z') g :=
    ComposableArrows.mk₁_surjective t
  rw [hg] at ht ⊢
  rw [show ComposableArrows.mk₁ g ⋙ preimageFunctor f =
    ComposableArrows.mk₁ ((preimageFunctor f).map g) from ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm]
  refine (OrderedElements.isCoCartesianEdge_iff _ _).2 ?_
  have h := (OrderedElements.isCoCartesianEdge_iff _ _).1 ht
  refine Eq.trans ?_ (congrArg ((subsets P).map (overArrow f z'.base)) h)
  exact (OrderedElements.map_map_apply _ _ _ _).trans
    ((congrArg (fun φ => (subsets P).map φ z.val) (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
      (OrderedElements.map_map_apply _ _ _ _).symm)

/-- A set over `[1]` and its preimage. -/
theorem exists_incl_monoidalPreimage (f : Y ⟶ X) (z : (monoidalQCoh (family P) X) _⦋0⦌)
    (hz : (monoidalQCoh.proj (family P) X).app _ z = NDelta.pt.{1} fun _ => ⦋1⦌) :
    ∃ v : (subsets P).obj (op X, FinPtd.of 1),
      (monoidalQCoh.incl (family P) X).app _ z = nerveEquiv.symm ⟨(op X, FinPtd.of 1), v⟩ ∧
      (monoidalQCoh.incl (family P) Y).app _ ((monoidalPreimage f).app _ z) =
        nerveEquiv.symm ⟨(op Y, FinPtd.of 1),
          pushSets P (a := (op X, FinPtd.of 1)) (b := (op Y, FinPtd.of 1)) (f.op, 𝟙 _) v⟩ := by
  obtain ⟨⟨b, v⟩, hbv⟩ := nerveEquiv.symm.surjective ((monoidalIso X).inv.app _ z)
  have hback : ∀ Z : P.FullSubcategory, (monoidalIso Z).hom ≫ monoidalQCoh.incl (family P) Z =
      nerveMap (OrderedElements.precomp (sectFunctor Z) (subsets P)) := fun Z =>
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  obtain rfl : b = op (DeltaN.of fun _ => ⦋1⦌) := by
    have h : (monoidalIso X).inv ≫ nerveMap (OrderedElements.π (sectFunctor X ⋙ subsets P)) =
        monoidalQCoh.proj (family P) X :=
      (Iso.inv_comp_eq _).2 (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm
    have h' := (congrArg (fun φ => φ.app _ z) h).trans hz
    rw [NatTrans.comp_app_apply, ← hbv] at h'
    exact congrArg (fun s : ComposableArrows (DeltaN.{1} 1)ᵒᵖ 0 => s.obj 0) h'
  refine ⟨v, ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (⟨_, v⟩ :
      OrderedElements (sectFunctor X ⋙ subsets P)))) (hback X)).trans (ComposableArrows.ext₀ rfl))
    refine congrArg ((monoidalQCoh.incl (family P) X).app _) (Eq.symm ?_)
    refine Eq.trans ?_ (Iso.inv_hom_id_app_apply (monoidalIso X) _ z)
    exact congrArg ((monoidalIso X).hom.app _) hbv
  · refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋0⦌)
      (nerveEquiv.symm ((preimageFunctor f).obj ⟨_, v⟩))) (hback Y)).trans
        (ComposableArrows.ext₀ rfl))
    exact congrArg (fun s => (monoidalQCoh.incl (family P) Y).app _
      ((monoidalIso Y).hom.app _ s))
      ((congrArg ((nerveMap (preimageFunctor f)).app _) hbv.symm).trans (ComposableArrows.ext₀ rfl))

end MonoidalPullback

end AlgebraicGeometry.Scheme.SchemeFibreSanity

end
