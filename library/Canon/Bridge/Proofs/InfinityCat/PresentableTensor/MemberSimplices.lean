import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Members
import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver

/-!
# Simplices of the operad of presentable quasicategories over one pointed set

A simplex of the operad over the pointed set with `m` points besides the base point is a simplicial
functor whose families have `m` members and whose maps of pointed finite sets are identities.
Conjugating it by the morphisms to the members of one index gives a simplex over the set with one
such point, and these `m` simplices determine it and can be prescribed.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5.

## Main definitions

* `InfinityCat.PresentableFamily.IsOver m σ`: being over that pointed set.
* `InfinityCat.PresentableFamily.cylData`: the retract data of one index and a monotone map to
  `{0, 1}`.
* `InfinityCat.PresentableFamily.memberSimplex`: the simplex of members.

## Main results

* `InfinityCat.PresentableFamily.eq_of_memberSimplex_eq`: uniqueness.
* `InfinityCat.PresentableFamily.exists_memberSimplex_eq`: existence.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

namespace PresentableFamily

variable {m : ℕ} {J : Type u} [LinearOrder J]
  {σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj}

/-- A simplicial functor to the families is over the pointed set with `m` points besides the base
point: its families have `m` members and its simplices have identities as index maps. -/
def IsOver (m : ℕ) {J : Type u} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj) : Prop :=
  ∃ card : ∀ a : J, (σ.obj ⟨a⟩).1 = m,
    ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
      (i : Fin (σ.obj ⟨a⟩).1),
      ((σ.map ⟨a⟩ ⟨b⟩).app d v).1.1 i = some (Fin.cast ((card a).trans (card b).symm) i)

/-- The families of a simplicial functor over `m` points have `m` members. -/
theorem IsOver.card (h : IsOver m σ) (a : J) : (σ.obj ⟨a⟩).1 = m :=
  h.1 a

/-- The index maps of a simplicial functor over `m` points are identities. -/
theorem IsOver.index (h : IsOver m σ) (a b : J) (d : SimplexCategoryᵒᵖ)
    (v : (CoherentNerve.Chains a b).obj d) (i : Fin (σ.obj ⟨a⟩).1) :
    ((σ.map ⟨a⟩ ⟨b⟩).app d v).1.1 i = some (Fin.cast ((h.card a).trans (h.card b).symm) i) :=
  h.2 a b d v i

/-- The index map of a morphism is that of its vertex. -/
theorem index_homEquiv' {X Y : subcategory.{w, u}.Obj} (g : X ⟶ Y) :
    indexFunctor.map g = (homEquiv' X Y g).1.1 :=
  rfl

/-- The index map of a vertex is that of its morphism. -/
theorem index_homEquiv'_symm {X Y : subcategory.{w, u}.Obj} (z : (sHom X Y) _⦋0⦌) :
    indexFunctor.map ((homEquiv' X Y).symm z) = z.1.1 :=
  (index_homEquiv' _).trans (congrArg (fun t => t.1.1) ((homEquiv' X Y).apply_symm_apply z))

/-- The maps of an order functor. -/
theorem orderFunctor_map {C D : Type*} [Category.{u} C] [SimplicialCategory C] [Category D]
    {G : C ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G)
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) C) {a b : J} (hab : a ≤ b) :
    (CoherentNerve.orderFunctor hG S).map (homOfLE hab) =
      (CoherentNerve.underlying S ⋙ G).map (CoherentNerve.edgePath a b hab) :=
  rfl

/-- The maps of the image of a simplex in the nerve. -/
theorem toNerveApp_map {C D : Type*} [Category.{u} C] [SimplicialCategory C] [Category D]
    {G : C ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G) (n : ℕ)
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) C)
    {i j : Fin (n + 1)} (g : i ⟶ j)
    (hab : (ULift.up i : ULift.{u} (Fin (n + 1))) ≤ ULift.up j) :
    (CoherentNerve.toNerveApp hG n S).map g =
      (CoherentNerve.orderFunctor hG S).map (homOfLE hab) :=
  rfl

/-- The index map of a value at a vertex of the chains. -/
theorem index_app_homEquiv'
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj) {a b : J}
    (p : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) :
    ((σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (homEquiv' _ _ p)).1.1 =
      indexFunctor.map (X := σ.obj ⟨a⟩) (Y := σ.obj ⟨b⟩) ((CoherentNerve.underlying σ).map p) := by
  have h := CoherentNerve.underlying_map σ p
  generalize (σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (homEquiv' _ _ p) = z at h ⊢
  exact ((congrArg (indexFunctor.map (X := σ.obj ⟨a⟩) (Y := σ.obj ⟨b⟩)) h).trans
    (index_homEquiv'_symm z)).symm

/-- Every value of a simplicial functor has the index map of its order functor. -/
theorem index_eq_orderFunctor_map
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj) {a b : J}
    (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d) :
    ((σ.map ⟨a⟩ ⟨b⟩).app d v).1.1 =
      (CoherentNerve.orderFunctor isConstantOnEdges_indexFunctor σ).map (homOfLE hab) := by
  obtain ⟨p, hp⟩ := (homEquiv' (SimplicialThickening.mk a) (SimplicialThickening.mk b)).surjective
    ((CoherentNerve.Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop 0).op v)
  have h₁ : ((σ.map ⟨a⟩ ⟨b⟩).app d v).1.1 =
      ((σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (homEquiv' _ _ p)).1.1 := by
    refine Eq.trans ?_ (congrArg (fun z => ((σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) z).1.1) hp).symm
    refine Eq.trans ?_ (congrArg (fun z => z.1.1) (NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩)
      (SimplexCategory.const ⦋0⦌ d.unop 0).op v)).symm
    exact (index_map (SimplexCategory.const ⦋0⦌ d.unop 0).op _).symm
  have h₂ := CoherentNerve.map_underlying_eq_of_hom (G := indexFunctor.{w, u})
    isConstantOnEdges_indexFunctor σ (p := CoherentNerve.edgePath a b hab) (q := p)
    ⟨⟨⟨fun k hk => by
      rcases hk with rfl | rfl
      · exact p.left
      · exact p.right⟩⟩⟩
  have h₃ : (CoherentNerve.underlying σ ⋙ indexFunctor).map p = indexFunctor.map (X := σ.obj ⟨a⟩)
      (Y := σ.obj ⟨b⟩) ((CoherentNerve.underlying σ).map p) :=
    Functor.comp_map _ _ _
  exact (((h₁.trans (index_app_homEquiv' σ p)).trans h₃.symm).trans h₂.symm).trans
    (orderFunctor_map isConstantOnEdges_indexFunctor σ hab).symm

/-- A simplex over the vertex of `m` points is over `m` points. -/
theorem isOver_of_mem_ofSimplex {d : SimplexCategoryᵒᵖ} {σ : PrLTensor.{w, u}.obj d}
    (h : PrLTensor.proj.app d σ ∈ (Subcomplex.ofSimplex (NFin.pt.{u + 1} m)).obj d) :
    IsOver m σ := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  obtain ⟨hobj, hmap⟩ := (OperadicNerve.nFin_map_pt_eq_iff f _).1
    (hf.trans (PrLTensor.proj_app_eq_toNerveApp d σ))
  have hcard : ∀ a : ULift.{u} (Fin (d.unop.len + 1)), (σ.obj ⟨a⟩).1 = m := fun a =>
    congrArg ULift.down (hobj a.down)
  refine ⟨hcard, fun a b d' v i => ?_⟩
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  refine (congrFun (index_eq_orderFunctor_map σ hab d' v) i).trans ?_
  exact (congrFun (hmap a.down b.down (homOfLE hab)) i).trans
    (OperadicNerve.finPtd_eqToHom_apply ((hcard a).trans (hcard b).symm) i)

/-- A simplex over `m` points is over the vertex of `m` points. -/
theorem mem_ofSimplex_of_isOver {d : SimplexCategoryᵒᵖ} {σ : PrLTensor.{w, u}.obj d}
    (h : IsOver m σ) :
    PrLTensor.proj.app d σ ∈ (Subcomplex.ofSimplex (NFin.pt.{u + 1} m)).obj d := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const d.unop ⦋0⦌ 0,
    Eq.trans ?_ (PrLTensor.proj_app_eq_toNerveApp d σ).symm⟩
  refine (OperadicNerve.nFin_map_pt_eq_iff _ _).2
    ⟨fun i => congrArg FinPtd.of (h.card ⟨i⟩), fun i j g => ?_⟩
  have hab : (ULift.up i : ULift.{u} (Fin (d.unop.len + 1))) ≤ ULift.up j :=
    ULift.up_le.2 (leOfHom g)
  refine (toNerveApp_map isConstantOnEdges_indexFunctor d.unop.len σ g hab).trans ?_
  refine (index_eq_orderFunctor_map σ hab (op ⦋0⦌)
    (CoherentNerve.Chains.edge _ _ hab (op ⦋0⦌))).symm.trans ?_
  funext k
  exact (h.index _ _ _ _ k).trans
    (OperadicNerve.finPtd_eqToHom_apply ((h.card ⟨i⟩).trans (h.card ⟨j⟩).symm) k).symm

/-- The family itself, or the one-member family of one of its members. -/
def cylObj (ε : Fin 2) (x : subcategory.{w, u}.Obj) (j : Fin x.1) : subcategory.{w, u}.Obj :=
  match ε with
  | 0 => x
  | 1 => single (x.2 j)

/-- The identity or the inclusion of the member. -/
def cylIncl (ε : Fin 2) (x : subcategory.{w, u}.Obj) (j : Fin x.1) : cylObj ε x j ⟶ x :=
  match ε with
  | 0 => 𝟙 x
  | 1 => memberIncl x j

/-- The identity or the morphism to the member. -/
def cylProj (ε : Fin 2) (x : subcategory.{w, u}.Obj) (j : Fin x.1) : x ⟶ cylObj ε x j :=
  match ε with
  | 0 => 𝟙 x
  | 1 => memberHom x j

/-- Both are retractions. -/
theorem cylIncl_comp_cylProj (ε : Fin 2) (x : subcategory.{w, u}.Obj) (j : Fin x.1) :
    cylIncl ε x j ≫ cylProj ε x j = 𝟙 _ := by
  fin_cases ε
  · exact Category.id_comp _
  · exact memberIncl_comp_memberHom x j

/-- Absorption of the retractions of the cylinder. -/
theorem sComp_cylProj_absorb {Y Z : subcategory.{w, u}.Obj} {d : SimplexCategoryᵒᵖ}
    (w : (sHom Y Z).obj d) (ε ε' : Fin 2) (hε : ε ≤ ε') (jy : Fin Y.1) (jz : Fin Z.1)
    (hw : ∀ i, w.1.1 i = some jz ↔ i = jy) :
    CoherentNerve.sComp (CoherentNerve.constSimplex (cylProj ε Y jy ≫ cylIncl ε Y jy) d)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (cylProj ε' Z jz) d)) =
      CoherentNerve.sComp w (CoherentNerve.constSimplex (cylProj ε' Z jz) d) := by
  fin_cases ε
  · change CoherentNerve.sComp (CoherentNerve.constSimplex (𝟙 Y ≫ 𝟙 Y) d) _ = _
    rw [Category.comp_id, CoherentNerve.constSimplex_id, CoherentNerve.sId_comp]
  · fin_cases ε'
    · exact absurd hε (by decide)
    · exact sComp_memberHom_absorb w jy jz hw

/-- The retract data of an index and a monotone map to `{0, 1}`. -/
def cylData (hσ : IsOver m σ) (i : Fin m) (t : J →o Fin 2) : CoherentNerve.RetractData σ where
  obj a := cylObj (t a) (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)
  incl a := cylIncl (t a) (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)
  proj a := cylProj (t a) (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)
  incl_proj a := cylIncl_comp_cylProj _ _ _
  absorb a b d v := by
    refine sComp_cylProj_absorb _ (t a) (t b)
      (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0))) _ _
      fun j => ?_
    refine (Iff.of_eq (congrArg (· = some _) (hσ.index a b d v j))).trans
      (Option.some_inj.trans ⟨fun h => Fin.ext ?_, fun h => ?_⟩)
    · exact (congrArg Fin.val h :)
    · subst h
      rfl

/-- Conjugation by the constant map `0` changes nothing. -/
theorem cylData_functor_zero (hσ : IsOver m σ) (i : Fin m) :
    (cylData hσ i (OrderHom.const J 0)).functor = σ :=
  CoherentNerve.RetractData.functor_eq_self _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The simplex of the members of one index. -/
def memberSimplex (hσ : IsOver m σ) (i : Fin m) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj :=
  (cylData hσ i (OrderHom.const J 1)).functor

/-- The index map of a simplex conjugated to members. -/
theorem index_sComp_member {X Y : subcategory.{w, u}.Obj} {d : SimplexCategoryᵒᵖ}
    (w : (sHom X Y).obj d) (jx : Fin X.1) (jy : Fin Y.1) (hw : w.1.1 jx = some jy) (q : Fin 1) :
    (CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl X jx) d)
      (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom Y jy) d))).1.1 q = some q :=
  ((bind_keepIndex_eq_some_iff (w.1.1 jx) jy q).2 hw)

/-- The simplex of members is over one point. -/
theorem isOver_memberSimplex (hσ : IsOver m σ) (i : Fin m) : IsOver 1 (memberSimplex hσ i) :=
  ⟨fun _ => rfl, fun a b d v q => index_sComp_member ((σ.map ⟨a⟩ ⟨b⟩).app d v)
    (Fin.cast (hσ.card a).symm i) (Fin.cast (hσ.card b).symm i)
    ((hσ.index a b d v _).trans (congrArg some (Fin.ext rfl))) q⟩

/-- Two simplices of mapping objects with identities as index maps agree, with their ends, if they
agree on all members. -/
theorem sigma_ext_of_members {d : SimplexCategoryᵒᵖ} {x y x' y' : subcategory.{w, u}.Obj}
    (hx : x.1 = m) (hy : y.1 = m) (hx' : x'.1 = m) (hy' : y'.1 = m)
    (w : (sHom x y).obj d) (w' : (sHom x' y').obj d)
    (hw : ∀ i, w.1.1 i = some (Fin.cast (hx.trans hy.symm) i))
    (hw' : ∀ i, w'.1.1 i = some (Fin.cast (hx'.trans hy'.symm) i))
    (h : ∀ i : Fin m,
      (⟨single (x.2 (Fin.cast hx.symm i)), single (y.2 (Fin.cast hy.symm i)),
        CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl x (Fin.cast hx.symm i)) d)
          (CoherentNerve.sComp w
            (CoherentNerve.constSimplex (memberHom y (Fin.cast hy.symm i)) d))⟩ :
          Σ X Y : subcategory.{w, u}.Obj, (sHom X Y).obj d) =
        ⟨single (x'.2 (Fin.cast hx'.symm i)), single (y'.2 (Fin.cast hy'.symm i)),
          CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl x' (Fin.cast hx'.symm i)) d)
            (CoherentNerve.sComp w'
              (CoherentNerve.constSimplex (memberHom y' (Fin.cast hy'.symm i)) d))⟩) :
    (⟨x, y, w⟩ : Σ X Y : subcategory.{w, u}.Obj, (sHom X Y).obj d) = ⟨x', y', w'⟩ := by
  obtain ⟨k, X⟩ := x
  obtain ⟨l, Y⟩ := y
  obtain ⟨k', X'⟩ := x'
  obtain ⟨l', Y'⟩ := y'
  change k = m at hx
  change l = m at hy
  change k' = m at hx'
  change l' = m at hy'
  subst hx
  subst hy
  subst hx'
  subst hy'
  have hX : X = X' := funext fun i =>
    congrFun (eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst (h i))).2) (0 : Fin 1)
  have hY : Y = Y' := funext fun i =>
    congrFun (eq_of_heq (Sigma.mk.inj (congrArg (fun z => z.2.1) (h i))).2) (0 : Fin 1)
  subst hX
  subst hY
  obtain rfl : w = w' := sHom_ext_of_members (C := X) (D := Y) w w' hw hw' fun i =>
    eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (h i)).2)).2
  rfl

/-- A simplex over `m` points is determined by its simplices of members. -/
theorem eq_of_memberSimplex_eq
    {σ' : EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj}
    (hσ : IsOver m σ) (hσ' : IsOver m σ')
    (h : ∀ i, memberSimplex hσ i = memberSimplex hσ' i) : σ = σ' :=
  CoherentNerve.enrichedFunctor_ext_of_sigma fun a b d v =>
    sigma_ext_of_members (hσ.card a.as) (hσ.card b.as) (hσ'.card a.as) (hσ'.card b.as) _ _
      (hσ.index a.as b.as d v) (hσ'.index a.as b.as d v) fun i =>
        congrArg (fun F : EnrichedFunctor SSet.{u} (SimplicialThickening J)
            subcategory.{w, u}.Obj =>
          (⟨F.obj a, F.obj b, (F.map a b).app d v⟩ :
            Σ X Y : subcategory.{w, u}.Obj, (sHom X Y).obj d)) (h i)

/-- A family with one member is the one-member family of it. -/
theorem eq_single_of_fst_eq_one (x : subcategory.{w, u}.Obj) (h : x.1 = 1) :
    x = single (x.2 (Fin.cast h.symm 0)) := by
  obtain ⟨k, M⟩ := x
  change k = 1 at h
  subst h
  exact congrArg (Sigma.mk 1) (funext fun j => congrArg M (Subsingleton.elim (α := Fin 1) _ _))

/-- A simplex over one point is that of a coherent diagram of one-member families. -/
theorem exists_diagram_single_of_isOver
    (τ : EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj)
    (hτ : IsOver 1 τ) :
    ∃ (X : J → PresentableObj.{w, u}) (D : CoherentNerve.Diagram fun a => single (X a)),
      (∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d) (j : Fin 1),
        (D.app a b d v).1.1 j = some j) ∧ D.toFunctor = τ := by
  have hobj : ∀ a, single ((τ.obj ⟨a⟩).2 (Fin.cast (hτ.card a).symm 0)) = τ.obj ⟨a⟩ :=
    fun a => (eq_single_of_fst_eq_one _ (hτ.card a)).symm
  let R : CoherentNerve.RetractData τ :=
    { obj := fun a => single ((τ.obj ⟨a⟩).2 (Fin.cast (hτ.card a).symm 0))
      incl := fun a => eqToHom (hobj a)
      proj := fun a => eqToHom (hobj a).symm
      incl_proj := fun a => by rw [eqToHom_trans, eqToHom_refl]
      absorb := fun a b d v => by
        rw [eqToHom_trans, eqToHom_refl, CoherentNerve.constSimplex_id,
          CoherentNerve.sId_comp] }
  refine ⟨_, R.diagram, fun a b d v j => ?_,
    R.functor_eq_self hobj (fun _ => rfl) (fun _ => rfl)⟩
  have hi : ∀ {x y : subcategory.{w, u}.Obj} (e : x = y) (i : Fin x.1),
      (CoherentNerve.constSimplex (eqToHom e) d).1.1 i =
        some (Fin.cast (congrArg (fun z : subcategory.{w, u}.Obj => z.1) e) i) := by
    rintro x y rfl i
    rw [eqToHom_refl, CoherentNerve.constSimplex_id]
    rfl
  change CatFamily.compIndex (CoherentNerve.constSimplex (eqToHom (hobj a)) d).1.1
    (CatFamily.compIndex ((τ.map ⟨a⟩ ⟨b⟩).app d v).1.1
      (CoherentNerve.constSimplex (eqToHom (hobj b).symm) d).1.1) j = some j
  refine (congrArg (Option.bind · _) (hi (hobj a) j)).trans ?_
  refine (congrArg (Option.bind · _) (hτ.index a b d v _)).trans ?_
  refine (hi (hobj b).symm _).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- Coherent diagrams of one-member families assemble. -/
theorem exists_diagram_of_members (X : Fin m → J → PresentableObj.{w, u})
    (D : ∀ i, CoherentNerve.Diagram fun a => single (X i a))
    (hD : ∀ (i : Fin m) (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
      (j : Fin 1), ((D i).app a b d v).1.1 j = some j) :
    ∃ E : CoherentNerve.Diagram fun a => ofFn fun i => X i a,
      (∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d) (i : Fin m),
        (E.app a b d v).1.1 i = some i) ∧
      ∀ (i : Fin m) (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d),
        CoherentNerve.sComp
          (CoherentNerve.constSimplex (memberIncl (ofFn fun i => X i a) i) d)
          (CoherentNerve.sComp (E.app a b d v)
            (CoherentNerve.constSimplex (memberHom (ofFn fun i => X i b) i) d)) =
          (D i).app a b d v := by
  choose W hW1 hW2 using fun (a b : J) (d : SimplexCategoryᵒᵖ)
      (v : (CoherentNerve.Chains a b).obj d) =>
    exists_sHom_of_members (C := fun i => X i a) (D := fun i => X i b)
      (fun i => (D i).app a b d v) (fun i j => hD i a b d v j)
  refine ⟨⟨W, ?_, ?_, ?_⟩, hW1, fun i a b d v => hW2 a b d v i⟩
  · intro a b d d' θ s
    refine sHom_ext_of_members _ _ (hW1 a b d' _) (fun i => hW1 a b d s i) fun i => ?_
    rw [hW2, (D i).app_map, ← hW2 a b d s i, CoherentNerve.sComp_map, CoherentNerve.sComp_map,
      CoherentNerve.map_constSimplex, CoherentNerve.map_constSimplex]
  · intro a d
    refine sHom_ext_of_members _ _ (hW1 a a d _) (fun i => rfl) fun i => ?_
    rw [hW2, (D i).app_id, CoherentNerve.sId_comp, CoherentNerve.sComp_constSimplex,
      memberIncl_comp_memberHom, CoherentNerve.constSimplex_id]
  · intro a c b d s t
    refine sHom_ext_of_members _ _ (hW1 a b d _)
      (fun i => (congrArg (Option.bind · _) (hW1 a c d s i)).trans (hW1 c b d t i)) fun i => ?_
    have ab := sComp_memberHom_absorb (W c b d t) i i fun k =>
      (Iff.of_eq (congrArg (· = some i) (hW1 c b d t k))).trans Option.some_inj
    rw [hW2, (D i).app_comp, ← hW2 a c d s i, ← hW2 c b d t i]
    conv_rhs => rw [CoherentNerve.sComp_assoc (W a c d s), ← ab,
      ← CoherentNerve.sComp_constSimplex]
    simp only [CoherentNerve.sComp_assoc]

/-- Simplices over one point are the simplices of members of a simplex over `m` points. -/
theorem exists_memberSimplex_eq
    (τ : Fin m → EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj)
    (hτ : ∀ i, IsOver 1 (τ i)) :
    ∃ (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) subcategory.{w, u}.Obj)
      (hσ : IsOver m σ), ∀ i, memberSimplex hσ i = τ i := by
  choose X D hD hDτ using fun i => exists_diagram_single_of_isOver (τ i) (hτ i)
  obtain ⟨E, hE1, hE2⟩ := exists_diagram_of_members X D hD
  refine ⟨E.toFunctor, ⟨fun _ => rfl, fun a b d v i => hE1 a b d v i⟩, fun i => ?_⟩
  rw [← hDτ i]
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun a b => ?_)
  refine (Category.comp_id _).trans ?_
  ext d v
  exact hE2 i a.as b.as d v

/-- Restriction along a monotone map keeps being over `m` points. -/
theorem isOver_comap {K : Type u} [LinearOrder K] (hσ : IsOver m σ) (f : K →o J) :
    IsOver m ((SimplicialThickening.functor f).comp SSet σ) :=
  ⟨fun k => hσ.card (f k),
    fun a b d v i => hσ.index (f a) (f b) d (CoherentNerve.Chains.push f v) i⟩

end PresentableFamily

end InfinityCat
