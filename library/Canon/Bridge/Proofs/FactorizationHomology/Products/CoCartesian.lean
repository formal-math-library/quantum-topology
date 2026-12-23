/-
The coCartesian edges of the simplicial set of finite families of locally presentable linear
categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.UniversalHom
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.PrOperad.Inert
import Canon.Lemmas.PrOperad.Simplices

/-!
# CoCartesian edges of families of locally presentable linear categories

An edge of `PrOp k` is coCartesian over pointed finite sets if and only if the morphism that it
stands for has universal coordinates, and the structure map is a coCartesian fibration.

## Main results

* `FactorizationHomology.Bridge.IsUniversalHom.isCoCartesianEdge`: morphisms with universal
  coordinates give coCartesian edges.
* `FactorizationHomology.Bridge.isCoCartesianFibration_proj`: the structure map is a coCartesian
  fibration.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory
  PrTensor PrTensor.PrOp.Fam InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

section Nerve

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C)

/-- Functors to a full subcategory with equal composites with the inclusion are equal. -/
theorem lift_congr {A : Type*} [Category A] {F F' : A ⥤ C} (h : F = F') (hF : ∀ a, P (F.obj a))
    (hF' : ∀ a, P (F'.obj a)) : P.lift F hF = P.lift F' hF' := by
  subst h
  rfl

/-- Maps to the nerve of a full subcategory are determined by their composites with the
inclusion. -/
theorem nerve_hom_ext_ι {M : SSet.{max u v}} {f f' : M ⟶ nerve P.FullSubcategory}
    (h : f ≫ nerveMap P.ι = f' ≫ nerveMap P.ι) : f = f' := by
  ext d s
  exact lift_congr P (congrArg (fun φ : M ⟶ nerve C => φ.app d s) h)
    (fun a => ((f.app d s).obj a).2) (fun a => ((f'.app d s).obj a).2)

/-- A map to a nerve all of whose values have their objects in a full subcategory. -/
def nerveLift {M : SSet.{max u v}} (f : M ⟶ nerve C) (h : ∀ d s i, P ((f.app d s).obj i)) :
    M ⟶ nerve P.FullSubcategory where
  app d := ↾fun s => P.lift (f.app d s) (h d s)
  naturality d d' θ := by
    ext s
    exact lift_congr P (NatTrans.naturality_apply f θ s) (h d' _) fun _ => h d s _

/-- A full subcategory of a groupoid is a groupoid. -/
theorem kanComplex_nerve_fullSubcategory {C : Type u} [Groupoid.{v} C] (P : ObjectProperty C) :
    SSet.KanComplex (nerve P.FullSubcategory) := by
  let : Groupoid.{v} P.FullSubcategory := Groupoid.ofIsIso fun f => isIso_of_reflects_iso f P.ι
  exact HigherCat.kanComplex_nerve_of_groupoid P.FullSubcategory

end Nerve

variable {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k}

/-- Composition with a morphism of families, as a functor of the groupoids of morphisms. -/
abbrev precomp (e : X ⟶ Y) (Z : PrOp.Fam.{w} k) : (Y ⟶ Z) ⥤ (X ⟶ Z) :=
  Functor.prod' ((Functor.const _).obj e) (𝟭 (Y ⟶ Z)) ⋙ PrOp.Fam.compFunctor X Y Z

/-- Morphisms with equal index maps have equal maps of pointed sets. -/
theorem fst_eq_of_index_eq {f g : X ⟶ Y} (h : Hom.index f = Hom.index g) : f.1.1 = g.1.1 := by
  funext o
  cases o with
  | none => exact f.2.1.trans g.2.1.symm
  | some i => exact congrFun h i

/-- A simplex of morphisms lies over a map of pointed sets when all its vertices do. -/
theorem over_iff {β : Fin X.1 → Option (Fin Y.1)} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) :
    CoherentNerve.Over (PrOp.Fam.indexFunctor k) β x ↔
      ∀ i, Hom.index ((x : ComposableArrows (X ⟶ Y) d.unop.len).obj i) = β := by
  refine forall_congr' fun i => ?_
  exact iff_of_eq (congrArg (fun z : X ⟶ Y => Hom.index z = β) (homEquiv'_symm_eq _))

/-- Composing with the constant simplex at a morphism is composition with this morphism. -/
theorem sComp_constSimplex (e : X ⟶ Y) {d : SimplexCategoryᵒᵖ} (y : (sHom Y Z).obj d) :
    CoherentNerve.sComp (CoherentNerve.constSimplex e d) y =
      (nerveMap (precomp e Z)).app d y := by
  unfold CoherentNerve.constSimplex
  rw [homEquiv'_eq]
  rfl

namespace IsUniversalHom

variable {e : X ⟶ Y}

/-- The full subcategory of the morphisms over a map of indices. -/
abbrev overMap (Y Z : PrOp.Fam.{w} k) (β : Fin Y.1 → Option (Fin Z.1)) : ObjectProperty (Y ⟶ Z) :=
  fun g => Hom.index g = β

/-- Composition with a morphism, between the morphisms over a map of indices and those over
the composite. -/
def precompOver (e : X ⟶ Y) (β : Fin Y.1 → Option (Fin Z.1)) :
    (overMap Y Z β).FullSubcategory ⥤
      (overMap X Z fun i => (Hom.index e i).bind β).FullSubcategory :=
  ObjectProperty.lift _ ((overMap Y Z β).ι ⋙ precomp e Z) fun g => funext fun i =>
    (Hom.index_comp e g.1 i).trans (congrArg (fun b => (Hom.index e i).bind b) g.2)

/-- On 2-cells composition with a morphism is left whiskering. -/
theorem precomp_map_val (e : X ⟶ Y) {g g' : Y ⟶ Z} (a : g ⟶ g') :
    ((precomp e Z).map a).1.hom = Functor.whiskerLeft (Hom.functor e) a.1.hom := by
  change (𝟙 (Hom.functor e) : Hom.functor e ⟶ Hom.functor e) ◫ a.1.hom = _
  ext x : 2
  simp

/-- Composition with a morphism with universal coordinates is an equivalence between the
morphisms over a map of indices and those over the composite. -/
theorem isEquivalence_precompOver (he : IsUniversalHom e) (β : Fin Y.1 → Option (Fin Z.1)) :
    (precompOver e β).IsEquivalence := by
  have key : ∀ {g g' : (overMap Y Z β).FullSubcategory} (a : g.1 ⟶ g'.1),
      ((precomp e Z).map a).1.hom = Functor.whiskerLeft (Hom.functor e) a.1.hom :=
    fun a => precomp_map_val e a
  have : (precompOver e β).Faithful := ⟨fun {g g'} a b h => by
    have h' := congrArg (fun u => ((overMap X Z _).ι.map u).1.hom) h
    refine ObjectProperty.hom_ext _ (hom₂_ext ((he.bijective_whiskerLeft g.1 g'.1
      (g.2.trans g'.2.symm)).1 ?_))
    exact (key a.hom).symm.trans (Eq.trans h' (key b.hom))⟩
  have : (precompOver e β).Full := ⟨fun {g g'} u => by
    have hb := he.bijective_whiskerLeft g.1 g'.1 (g.2.trans g'.2.symm)
    have hb' := he.bijective_whiskerLeft g'.1 g.1 (g'.2.trans g.2.symm)
    have hbg := he.bijective_whiskerLeft g.1 g.1 rfl
    have hbg' := he.bijective_whiskerLeft g'.1 g'.1 rfl
    let v : Hom.functor e ⋙ Hom.functor g.1 ≅ Hom.functor e ⋙ Hom.functor g'.1 := u.hom.1
    obtain ⟨a, ha⟩ := hb.2 v.hom
    obtain ⟨b, hbv⟩ := hb'.2 v.inv
    simp only at ha hbv
    refine ⟨ObjectProperty.homMk ⟨⟨a, b, hbg.1 ?_, hbg'.1 ?_⟩, fst_eq_of_index_eq
      (g.2.trans g'.2.symm)⟩, ObjectProperty.hom_ext _ (hom₂_ext ((key _).trans ha))⟩
    · simp [Functor.whiskerLeft_comp, ha, hbv]
    · simp [Functor.whiskerLeft_comp, ha, hbv]⟩
  have : (precompOver e β).EssSurj := ⟨fun h => by
    obtain ⟨g, hg, ⟨i⟩⟩ := he.exists_comp_iso h.1 β h.2
    exact ⟨⟨g, hg⟩, ⟨ObjectProperty.isoMk _ ((Groupoid.isoEquivHom _ _).symm
      ⟨i, fst_eq_of_index_eq ((funext fun x => (Hom.index_comp e g x).trans
        (congrArg (fun b => (Hom.index e x).bind b) hg)).trans h.2.symm)⟩)⟩⟩⟩
  exact { }

/-- A morphism with universal coordinates is homotopy coCartesian over pointed finite sets. -/
theorem isHomotopyCoCartesian (he : IsUniversalHom e) :
    CoherentNerve.IsHomotopyCoCartesian (PrOp.Fam.indexFunctor k) e := by
  intro Z β K S a b₀ bS ha hb₀ hbS h0 h1
  let PA := overMap Y Z β
  let PB := overMap X Z fun i => (Hom.index e i).bind β
  let F : PA.FullSubcategory ⥤ PB.FullSubcategory := precompOver e β
  have hF : F.IsEquivalence := he.isEquivalence_precompOver β
  have := kanComplex_nerve_fullSubcategory PA
  have := kanComplex_nerve_fullSubcategory PB
  let a' := nerveLift PA a fun d s => (over_iff _).1 (ha d s)
  let b₀' := nerveLift PB b₀ fun d s => (over_iff _).1 (hb₀ d s)
  let bS' := nerveLift PB bS fun d s => (over_iff _).1 (hbS d s)
  have h0' : SSet.ι₀ ≫ bS' = S.ι ≫ b₀' := nerve_hom_ext_ι PB h0
  have h1' : SSet.ι₁ ≫ bS' = a' ≫ nerveMap F := nerve_hom_ext_ι PB (by
    ext d s
    exact (h1 d s).trans (sComp_constSimplex e (a.app d s)))
  obtain ⟨y, b, hy, hb0, hbS2, hb1⟩ := InfinityCat.exists_extension_of_homotopyEquiv
    (nerveMap F) (nerveMap F.inv)
    (InfinityCat.nerveHomotopy F.asEquivalence.unitIso.hom)
    (InfinityCat.ι₀_nerveHomotopy _) (InfinityCat.ι₁_nerveHomotopy _)
    (InfinityCat.nerveHomotopy F.asEquivalence.counitIso.inv)
    (InfinityCat.ι₀_nerveHomotopy _) (InfinityCat.ι₁_nerveHomotopy _)
    S a' b₀' bS' h0' h1'
  refine ⟨y ≫ nerveMap PA.ι, b ≫ nerveMap PB.ι,
    fun d s => (over_iff _).2 fun i => ((y.app d s).obj i).2, ?_, ?_, ?_, fun d s => ?_⟩
  · rw [← Category.assoc, hy]
    rfl
  · rw [← Category.assoc, hb0]
    rfl
  · rw [← Category.assoc, hbS2]
    rfl
  · rw [sComp_constSimplex]
    exact congrArg (fun φ : K ⟶ nerve PB.FullSubcategory => (φ ≫ nerveMap PB.ι).app d s) hb1

/-- A morphism with universal coordinates gives a coCartesian edge. -/
theorem isCoCartesianEdge (he : IsUniversalHom e) :
    IsCoCartesianEdge (PrOp.proj k) (PrOp.edge e) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian
    (PrOp.Fam.indexFunctor k) (PrOp.Fam.isConstantOnEdges_indexFunctor k) (PrOp.proj k)
    (fun _ _ => rfl) e he.isHomotopyCoCartesian

end IsUniversalHom

/-- The coordinates of a morphism over the identity map of indices are functors of one
variable. -/
theorem exists_functor_of_index_eq_some {n : ℕ} {P Q : Fin n → Pr.{w, w, w+1} k}
    (g : PrOp.Fam.of P ⟶ PrOp.Fam.of Q) (hg : Hom.index g = some) (j : Fin n) :
    ∃ F : (P j).carrier ⥤ (Q j).carrier, Canon.IsCocontinuousLinear k F ∧
      Hom.functor g ⋙ Pi.eval (fun j => (PrOp.Fam.of Q).cat j) j =
        Pi.eval (fun i => (PrOp.Fam.of P).cat i) j ⋙ F := by
  have hne : ∀ i, Nonempty ((PrOp.Fam.of P).cat i) := fun i => nonempty_carrier (P i)
  let x : (PrOp.Fam.of P).total := fun i => (hne i).some
  obtain ⟨h₁, h₂, h₃⟩ := Hom.additive_linear_preservesColimits_single_comp g
    (congrFun hg j) x
  refine ⟨PrTensor.single x j ⋙ Hom.functor g ⋙ Pi.eval (fun j => (PrOp.Fam.of Q).cat j) j,
    ⟨h₁, h₂, h₃⟩, ?_⟩
  obtain ⟨G, -, hG⟩ := exists_coord g hg j
  rw [hG, ← Functor.assoc, ← Functor.assoc]
  congr 1
  refine Functor.pi_ext _ _ fun i => ?_
  obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
  change _ = Pi.eval (fun i => (PrOp.Fam.of P).cat i) j ⋙ PrTensor.single x j ⋙
    Pi.eval (fun i => (PrOp.Fam.of P).cat i) j
  rw [single_comp_eval_self]
  rfl

/-- Morphisms over the identity map of indices compose. -/
theorem index_comp_eq_some {n : ℕ} {P Q R : Fin n → Pr.{w, w, w+1} k}
    {g : PrOp.Fam.of P ⟶ PrOp.Fam.of Q} {g' : PrOp.Fam.of Q ⟶ PrOp.Fam.of R}
    (hg : Hom.index g = some) (hg' : Hom.index g' = some) : Hom.index (g ≫ g') = some :=
  funext fun i => (Hom.index_comp g g' i).trans
    ((congrArg (fun b => b.bind (Hom.index g')) (congrFun hg i)).trans (congrFun hg' i))

/-- Two functors of one variable with composite isomorphic to the identity after evaluation
have composite isomorphic to the identity. -/
theorem nonempty_iso_of_eval {I : Type} [DecidableEq I] {C : I → Type u}
    [∀ i, Category.{v} (C i)]
    (x : ∀ i, C i) {j : I} (F : C j ⥤ C j) (e : Pi.eval C j ⋙ F ≅ Pi.eval C j) :
    Nonempty (F ≅ 𝟭 (C j)) := by
  have h : PrTensor.single x j ⋙ Pi.eval C j = 𝟭 (C j) := single_comp_eval_self x j
  exact ⟨(Functor.leftUnitor F).symm ≪≫ Functor.isoWhiskerRight (eqToIso h.symm) F ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (PrTensor.single x j) e ≪≫ eqToIso h⟩

/-- Composites of cocontinuous linear functors are cocontinuous linear. -/
theorem isCocontinuousLinear_comp {A B C : Pr.{w, w, w+1} k} {F : A.carrier ⥤ B.carrier}
    {G : B.carrier ⥤ C.carrier} (hF : Canon.IsCocontinuousLinear k F)
    (hG : Canon.IsCocontinuousLinear k G) : Canon.IsCocontinuousLinear k (F ⋙ G) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The morphism of an edge coCartesian over pointed finite sets has universal coordinates. -/
theorem isUniversalHom_of_isCoCartesianEdge {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k}
    (f : X ⟶ Y) (hf : IsCoCartesianEdge (PrOp.proj k) (PrOp.edge f)) : IsUniversalHom f := by
  obtain ⟨n, Q⟩ := Y
  obtain ⟨P, e, hei, he⟩ := exists_isUniversalHom X (n := n) (Hom.index f)
  obtain ⟨g, hg, ⟨ig⟩⟩ := he.exists_comp_iso f some
    (funext fun i => by rw [hei]; cases Hom.index f i <;> rfl)
  let φ : (indexFunctor k).obj X ⟶ FinPtd.of n := Hom.index f
  -- a morphism back, itself coCartesian
  have hpe : ∀ {A B : PrOp.Fam.{w} k} (u : A ⟶ B), (PrOp.proj k).app (op ⦋1⦌) (PrOp.edge u) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of A.1) (X₁ := FinPtd.of B.1) (Hom.index u) :=
    fun u => PrOp.proj_app_edge u
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := hf.exists_two_simplex (PrOp.edge e)
    ((PrOp.δ_one_edge e).trans (PrOp.δ_one_edge f).symm)
    (ComposableArrows.mk₂ φ (𝟙 (FinPtd.of n)))
    ((nerve.δ₂_mk₂_eq _ _).trans (hpe f).symm)
    ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁
      ((Category.comp_id φ).trans (show φ = Hom.index e from hei.symm))).trans (hpe e).symm))
  obtain ⟨g', ε, hσ₀, hε₁, hε₀⟩ :=
    CoherentNerve.exists_edge_of_two_simplex_of_faces f e σ hσ₂ hσ₁
  have hσ₀' : (PrOp k).δ 0 σ = PrOp.edge g' := hσ₀
  have hg' : Hom.index g' = some := by
    have h₁ := hpe g'
    rw [← hσ₀', SSet.δ_naturality_apply, hσp] at h₁
    obtain ⟨_, _, h₂⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1
      ((nerve.δ₀_mk₂_eq φ (𝟙 (FinPtd.of n))).symm.trans h₁)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂
    exact h₂.symm
  obtain ⟨a⟩ := (PrOp.Fam.exists_edge_iff_nonempty_hom e (f ≫ g')).1 ⟨ε, hε₁, hε₀⟩
  have i₁ : Hom.functor e ≅ Hom.functor f ⋙ Hom.functor g' := a.1
  have hco : IsCoCartesianEdge (PrOp.proj k) (PrOp.edge g') := hσ₀' ▸
    IsCoCartesianEdge.of_triangle PrOp.innerFibration_proj σ (hσ₂ ▸ hf)
      (hσ₁ ▸ he.isCoCartesianEdge)
  -- a right inverse of the morphism back
  let ψ : FinPtd.of.{w + 2} n ⟶ FinPtd.of n := some
  obtain ⟨ρ, hρ₂, hρ₁, -⟩ := hco.exists_two_simplex (PrOp.edge (𝟙 (PrOp.Fam.of Q)))
    ((PrOp.δ_one_edge (𝟙 (PrOp.Fam.of Q))).trans (PrOp.δ_one_edge g').symm)
    (ComposableArrows.mk₂ ψ ψ)
    ((nerve.δ₂_mk₂_eq _ _).trans
      ((congrArg ComposableArrows.mk₁ (show ψ = Hom.index g' from hg'.symm)).trans (hpe g').symm))
    ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁
      (show ψ ≫ ψ = ψ from Category.comp_id ψ)).trans (hpe (𝟙 (PrOp.Fam.of Q))).symm))
  obtain ⟨h, ε', -, hε'₁, hε'₀⟩ :=
    CoherentNerve.exists_edge_of_two_simplex_of_faces g' (𝟙 (PrOp.Fam.of Q)) ρ hρ₂ hρ₁
  obtain ⟨a'⟩ := (PrOp.Fam.exists_edge_iff_nonempty_hom (𝟙 _) (g' ≫ h)).1 ⟨ε', hε'₁, hε'₀⟩
  have i₂ : 𝟭 _ ≅ Hom.functor g' ⋙ Hom.functor h := a'.1
  -- the two are inverse
  obtain ⟨η, hη⟩ : ∃ η : Hom.functor (𝟙 (PrOp.Fam.of P)) ⟶ Hom.functor (g ≫ g'),
      Functor.whiskerLeft (Hom.functor e) η =
        (i₁ ≪≫ Functor.isoWhiskerRight ig.symm (Hom.functor g')).hom :=
    (he.bijective_whiskerLeft (𝟙 _) (g ≫ g') (index_comp_eq_some hg hg').symm).2 _
  have : IsIso η := by
    obtain ⟨θ, hθ⟩ : ∃ θ : Hom.functor (g ≫ g') ⟶ Hom.functor (𝟙 (PrOp.Fam.of P)),
        Functor.whiskerLeft (Hom.functor e) θ =
          (i₁ ≪≫ Functor.isoWhiskerRight ig.symm (Hom.functor g')).inv :=
      (he.bijective_whiskerLeft (g ≫ g') (𝟙 _) (index_comp_eq_some hg hg')).2 _
    refine ⟨θ, (he.bijective_whiskerLeft _ _ rfl).1 ?_, (he.bijective_whiskerLeft _ _ rfl).1 ?_⟩
    · simp only [Functor.whiskerLeft_comp, hη, hθ, Functor.whiskerLeft_id']
      exact Iso.hom_inv_id _
    · simp only [Functor.whiskerLeft_comp, hη, hθ, Functor.whiskerLeft_id']
      exact Iso.inv_hom_id _
  have i₃ : 𝟭 _ ≅ Hom.functor g ⋙ Hom.functor g' := @asIso _ _ _ _ η ‹IsIso η›
  have i₄ : Hom.functor g' ⋙ Hom.functor g ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft (Hom.functor g') ((Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (Hom.functor g) i₂ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i₃.symm (Hom.functor h) ≪≫ Functor.leftUnitor _) ≪≫ i₂.symm
  -- the coordinates
  have hne₁ : ∀ i, Nonempty ((PrOp.Fam.of P).cat i) := fun i => nonempty_carrier (P i)
  have hne₂ : ∀ i, Nonempty ((PrOp.Fam.of Q).cat i) := fun i => nonempty_carrier (Q i)
  intro j
  obtain ⟨F, hF, hFeq⟩ := exists_functor_of_index_eq_some g hg j
  obtain ⟨F', hF', hF'eq⟩ := exists_functor_of_index_eq_some g' hg' j
  obtain ⟨u⟩ := nonempty_iso_of_eval (fun i => (hne₁ i).some) (F ⋙ F')
    (eqToIso (by rw [← Functor.assoc, ← hFeq, Functor.assoc, ← hF'eq, ← Functor.assoc]) ≪≫
      Functor.isoWhiskerRight i₃.symm (Pi.eval _ j))
  obtain ⟨u'⟩ := nonempty_iso_of_eval (fun i => (hne₂ i).some) (F' ⋙ F)
    (eqToIso (by rw [← Functor.assoc, ← hF'eq, Functor.assoc, ← hFeq, ← Functor.assoc]) ≪≫
      Functor.isoWhiskerRight i₄ (Pi.eval _ j))
  have hU : IsUniversal (idTests (P j)) (idTests (Q j)) F :=
    IsUniversal.of_equivalence (CategoryTheory.Equivalence.mk F F' u.symm u')
      fun D G => ⟨fun hG => isTested_id_iff.2 (isCocontinuousLinear_comp hF (isTested_id_iff.1 hG)),
        fun hG => isTested_id_iff.2 (isCocontinuousLinear_of_iso
          ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight u' G ≪≫
            Functor.leftUnitor G) (isCocontinuousLinear_comp hF' (isTested_id_iff.1 hG)))⟩
  obtain ⟨T, hT, hTeq⟩ := he j
  have hT' : IsUniversal
      (piTests fun i : {i : Fin X.1 // Hom.index e i = some j} => idTests (X.2 i.1))
      (idTests (Q j)) (T ⋙ F) := hT.comp hU
  revert hT' hTeq T
  rw [hei]
  intro T _ hTeq hT'
  obtain ⟨G, hG, hGeq⟩ := exists_coord f rfl j
  have i₅ : Pi.comap (fun i => X.cat i)
      (Subtype.val : {i : Fin X.1 // Hom.index f i = some j} → _) ⋙ (T ⋙ F) ≅
      Pi.comap (fun i => X.cat i) Subtype.val ⋙ G :=
    eqToIso (by rw [← Functor.assoc, ← hTeq, Functor.assoc, ← hFeq, ← Functor.assoc]; rfl) ≪≫
      Functor.isoWhiskerRight ig (Pi.eval _ j) ≪≫ eqToIso hGeq
  have hb := bijective_whiskerLeft_comap (fun i => X.2 i) (D := (Q j).carrier)
    (ι := (Subtype.val : {i : Fin X.1 // Hom.index f i = some j} → _)) Subtype.val_injective
  obtain ⟨a₁, ha₁⟩ := (hb (T ⋙ F) G).2 i₅.hom
  obtain ⟨a₂, ha₂⟩ := (hb G (T ⋙ F)).2 i₅.inv
  simp only at ha₁ ha₂
  exact ⟨G, hT'.of_iso ⟨a₁, a₂, (hb _ _).1 (by simp [Functor.whiskerLeft_comp, ha₁, ha₂]),
    (hb _ _).1 (by simp [Functor.whiskerLeft_comp, ha₁, ha₂])⟩, hGeq⟩

/-- **The structure map of `PrOp k` is a coCartesian fibration.** -/
theorem isCoCartesianFibration_proj (k : Type w) [CommRing k] :
    IsCoCartesianFibration (PrOp.proj.{w} k) := by
  refine ⟨PrOp.innerFibration_proj, fun x φ hφ => ?_⟩
  obtain ⟨A, B, u, rfl⟩ := ComposableArrows.mk₁_surjective φ
  rw [PrOp.proj_app_vertex] at hφ
  obtain rfl : A = FinPtd.of (PrOp.family x).1 :=
    (congrArg (fun y : ComposableArrows FinPtd.{w + 2} 0 => y.obj 0) hφ :)
  obtain ⟨P, e, he, hU⟩ := exists_isUniversalHom (PrOp.family x) (n := B.card) u
  refine ⟨PrOp.edge e, (PrOp.δ_one_edge e).trans (PrOp.vertex_family x), ?_,
    hU.isCoCartesianEdge⟩
  rw [PrOp.proj_app_edge]
  exact congrArg ComposableArrows.mk₁ he

end FactorizationHomology.Bridge
