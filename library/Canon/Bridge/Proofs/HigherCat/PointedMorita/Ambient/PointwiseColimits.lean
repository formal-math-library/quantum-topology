import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.ConeColimits
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SectionMaps

/-!
# Pointwise colimits of sections

A diagram of sections over `X` of a diagram of quasicategories which at every vertex of `X` has a
colimit preserved by the arrows out of that vertex has a pointwise colimit cone, and restriction
of cocones under such a cone to its base is a trivial fibration. So colimits of sections exist and
are pointwise.

## Main definitions

* `Canon.NerveSection.IsPointwiseColimitCone`

## Main results

* `Canon.NerveSection.exists_pointwiseCone`
* `Canon.NerveSection.rlp_reindex_of_pointwise`
* `Canon.NerveSection.isColimitCylinder_of_pointwise`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Join

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}} {X : SSet.{0}} {p : X ⟶ nerve I}
  {K : Type} [SmallCategory K]

/-- Transporting a simplex keeps it. -/
theorem map_eqToHom_app_heq {a b : I} (h : a = b) {m : SimplexCategoryᵒᵖ} (x : (F.obj a).obj m) :
    HEq ((F.map (eqToHom h)).app m x) x := by
  subst h
  simp

/-- A cone of sections is pointwise a colimit, after every arrow out of the vertices. -/
def IsPointwiseColimitCone
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⟶ sectionSpace p F) : Prop :=
  ∀ (v : X _⦋0⦌) (c : I) (h : (chain p v).right ⟶ c),
    IsLeftExtendedMap (Join.inclLeft K (Fin 1)) (g ≫ evalSpace v ≫ F.map h)

/-- Pointwise colimits, preserved by the arrows out of the vertices, assemble into a cone of
sections. -/
theorem exists_pointwiseCone (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (d : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ sectionSpace p F)
    (hd : ∀ v : X _⦋0⦌, ∃ (k : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶
        F.obj (chain p v).right) (z : (F.obj (chain p v).right) _⦋0⦌),
      SSet.ι₀ ≫ k = d ≫ evalSpace v ∧ SSet.ι₁ ≫ k = SSet.const z ∧
        ∀ (c : I) (h : (chain p v).right ⟶ c),
          SSet.IsColimitCylinder (k ≫ F.map h) ((F.map h).app _ z)) :
    ∃ g, SSet.uliftFunctor.{u, 0}.map (nerveMap (Join.inclLeft K (Fin 1))) ≫ g = d ∧
      IsPointwiseColimitCone g := by
  classical
  choose k z hk₀ hk₁ hcol using hd
  have hcone := fun v ↦
    haveI := hF (chain p v).right
    JoinFill.exists_cone (k v) (z v) (hk₁ v)
  choose G hGl hGpt hGcol using hcone
  let j := Join.inclLeft K (Fin 1)
  have hGd : ∀ v, SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ G v = d ≫ evalSpace v := fun v ↦
    (hGl v).trans (hk₀ v)
  have hLE : ∀ v c (h : (chain p v).right ⟶ c), IsLeftExtendedMap j (G v ≫ F.map h) := by
    intro v c h
    have := hF c
    refine JoinFill.isLeftExtendedMap_inclLeft _ ?_
    have hz : (G v ≫ F.map h).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Join.right 0)⟩ =
        (F.map h).app _ (z v) := congrArg ((F.map h).app _) (hGpt v)
    rw [hz]
    exact hGcol v (F.map h) (hcol v c h)
  let A : X.Subcomplex := X.skeleton 1
  let R : (nerve (K ⋆ Fin 1)).Subcomplex := SSet.Subcomplex.range (nerveMap j)
  let Y : Option (X _⦋0⦌) → SSet.{0} := fun o ↦
    match o with
    | none => X ⊗ nerve K
    | some _ => nerve (K ⋆ Fin 1)
  let φ : ∀ o, Y o ⟶ X ⊗ nerve (K ⋆ Fin 1) := fun o ↦
    match o with
    | none => X ◁ nerveMap j
    | some v => vertexIncl _ v
  let tt : ∀ o, NerveSection (φ o ≫ fst X (nerve (K ⋆ Fin 1)) ≫ p) F := fun o ↦
    match o with
    | none => sectionOfMap d
    | some v => ofConst (vertexIncl_comp v) (G v)
  have hj : ∀ {m : SimplexCategoryᵒᵖ} {x y : (nerve K).obj m},
      (nerveMap j).app m x = (nerveMap j).app m y → x = y := fun {m x y} e ↦
    NerveSplit.eq_of_comp_faithful (G := j)
      (fun l ↦ Join.left.inj (Functor.congr_obj e l)) e
  have hvert : ∀ {m : SimplexCategoryᵒᵖ} {v w : X _⦋0⦌},
      X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v =
        X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op w → v = w := fun {m v w} e ↦ by
    have := congrArg (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op) e
    rwa [← X.map_comp_apply, ← X.map_comp_apply, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ m.unop 0 ≫ m.unop.const ⦋0⦌ 0) (𝟙 _), op_id,
      X.map_id_apply, X.map_id_apply] at this
  have hmix : ∀ {m : SimplexCategoryᵒᵖ} (v : X _⦋0⦌) (b : (nerve (K ⋆ Fin 1)).obj m)
      (y : (X ⊗ nerve K).obj m), (vertexIncl _ v).app m b = (X ◁ nerveMap j).app m y →
        HEq ((tt (some v)).app b) ((tt none).app y) := by
    intro m v b ⟨x, b'⟩ e
    obtain rfl : (SSet.const v : nerve (K ⋆ Fin 1) ⟶ X).app m b = x := congrArg Prod.fst e
    obtain rfl : b = (nerveMap j).app m b' := congrArg Prod.snd e
    refine HEq.trans (app_congr_heq (tt (some v)) rfl) ?_
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hGd v) m) ⟨b'⟩
    have h₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (constPush_sectionOfMap d v) m) ⟨b'⟩
    show HEq ((F.map _).app m ((G v).app m ⟨(nerveMap j).app m b'⟩)) _
    rw [show (G v).app m ⟨(nerveMap j).app m b'⟩ = _ from h₁.trans h₂.symm]
    exact (heq_of_eq (RelativeNerve.map_eqToHom_map_eqToHom _ _ _)).trans
      (map_eqToHom_app_heq _ _)
  obtain ⟨s, hs⟩ := exists_of_cover (p := fst X (nerve (K ⋆ Fin 1)) ≫ p) (F := F) φ
    (Q := A.unionProd R)
    (fun o {m} y ↦ match o with
      | none => Or.inl ⟨trivial, y.2, rfl⟩
      | some v => Or.inr ⟨A.map _ (SSet.mem_skeleton _ _ Nat.zero_lt_one), trivial⟩)
    (fun {m} x hx ↦ by
      rcases hx with ⟨-, b, hb⟩ | ⟨hA, -⟩
      · exact ⟨none, (x.1, b), Prod.ext rfl hb⟩
      · obtain ⟨v, hv⟩ := exists_eq_const (X := nerve (K ⋆ Fin 1)) hA x.2
        exact ⟨some v, x.2, Prod.ext hv.symm rfl⟩)
    tt (fun o o' {m} y y' e ↦ by
      match o, o' with
      | none, none =>
        obtain ⟨x, b⟩ := y
        obtain ⟨x', b'⟩ := y'
        obtain rfl : x = x' := congrArg (fun q : (X ⊗ nerve (K ⋆ Fin 1)).obj m ↦ q.1) e
        obtain rfl : b = b' := hj (congrArg (fun q : (X ⊗ nerve (K ⋆ Fin 1)).obj m ↦ q.2) e)
        rfl
      | some v, none => exact hmix v y y' e
      | none, some v => exact (hmix v y' y e.symm).symm
      | some v, some w =>
        obtain rfl : v = w := hvert (congrArg Prod.fst e)
        obtain rfl : y = y' := congrArg Prod.snd e
        rfl)
  have hpush : ∀ (v : X _⦋0⦌) (φ' : nerve (K ⋆ Fin 1) ⟶ (A.unionProd R : SSet.{0}))
      (hφ' : φ' ≫ (A.unionProd R).ι = vertexIncl _ v),
      constPush (s.pullback φ') (by rw [← Category.assoc, hφ']; exact vertexIncl_comp v) =
        G v := fun v φ' hφ' ↦ by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
    have e : φ'.app m b = ⟨(vertexIncl _ v).app m b,
        Or.inr ⟨A.map _ (SSet.mem_skeleton _ _ Nat.zero_lt_one), trivial⟩⟩ :=
      Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app hφ' m) b :)
    refine Eq.trans (map_app_congr s e _
      (eqToHom (show (chain p (X.map _ v)).right = (chain p v).right from
        congrArg (fun σ : ComposableArrows I m.unop.len ↦ σ.right)
          (NatTrans.naturality_apply p (SimplexCategory.const m.unop ⦋0⦌ 0).op v)))
      (eqToHom_trans _ _).symm) ?_
    refine (congrArg ((F.map (eqToHom _)).app m) (hs (some v) b)).trans ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (constPush_ofConst (vertexIncl_comp v) (G v)) m) ⟨b⟩
  obtain ⟨t, ht⟩ := exists_extension_firstVertex hF j
    (fun v ↦ SSet.mem_skeleton _ _ Nat.zero_lt_one) s fun m x _ _ v _ φ' hφ' c h ↦ by
      rw [hpush v φ' hφ']
      exact hLE v c h
  refine ⟨mapOfSection t, ?_, fun v c h ↦ ?_⟩
  · refine Eq.trans ?_ (mapOfSection_sectionOfMap d)
    have e : t.pullback (X ◁ nerveMap j) = sectionOfMap d :=
      NerveSection.ext (funext fun m ↦ funext fun y ↦
        (ht ⟨_, Or.inl ⟨trivial, y.2, rfl⟩⟩).trans (hs none y))
    refine Eq.trans ?_ (congrArg mapOfSection e)
    refine (mapOfSection_sectionOfMap _).symm.trans (congrArg mapOfSection ?_)
    rw [sectionOfMap_comp, sectionOfMap_mapOfSection]
  · let φ' : nerve (K ⋆ Fin 1) ⟶ (A.unionProd R : SSet.{0}) :=
      SSet.Subcomplex.lift (vertexIncl _ v) (by
        rintro m _ ⟨b, rfl⟩
        exact Or.inr ⟨A.map _ (SSet.mem_skeleton _ _ Nat.zero_lt_one), trivial⟩)
    suffices e : mapOfSection t ≫ evalSpace v = G v by
      rw [← Category.assoc, e]
      exact hLE v c h
    rw [← constPush_sectionOfMap, sectionOfMap_mapOfSection,
      ← hpush v φ' (SSet.Subcomplex.lift_ι _ _)]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
    exact congrArg ((F.map (eqToHom _)).app m) (ht (φ'.app m b))

/-- A point of a product of simplices off the boundary starts at the first vertices. -/
theorem first_vertex_of_notMem_boundary {n m : ℕ} {π : ((Δ[n] : SSet.{0}) ⊗ Δ[1]) _⦋m⦌}
    (h : π ∉ ((∂Δ[n]).unionProd ∂Δ[1] : ((Δ[n] : SSet.{0}) ⊗ Δ[1]).Subcomplex).obj _) :
    ((Δ[n] : SSet.{0}) ⊗ Δ[1]).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op π =
      (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) := by
  have key : ∀ {N : ℕ} (y : (Δ[N] : SSet.{0}) _⦋m⦌),
      y ∉ (∂Δ[N] : (Δ[N] : SSet.{0}).Subcomplex).obj _ →
      (Δ[N] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op y =
        SSet.stdSimplex.obj₀Equiv.symm 0 := fun {N} y hy ↦ by
    have hs : Function.Surjective (SSet.stdSimplex.objEquiv y).toOrderHom := not_not.1 hy
    obtain ⟨i, hi⟩ := hs 0
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ ?_)))
    exact le_antisymm (hi ▸ (SSet.stdSimplex.objEquiv y).toOrderHom.monotone (Fin.zero_le i))
      (Fin.zero_le _)
  exact Prod.ext (key π.1 fun h' ↦ h (Or.inr ⟨h', trivial⟩))
    (key π.2 fun h' ↦ h (Or.inl ⟨trivial, h'⟩))

open SSet in
/-- Sections given on the boundary of a prism of cone points and on the base of a cone which is
pointwise a colimit at the first vertices extend to the prism. -/
theorem exists_extension_coneBoundary (hF : ∀ i, SSet.Quasicategory (F.obj i)) {n : ℕ}
    (d : SSet.uliftFunctor.{u, 0}.obj (((∂Δ[n]).unionProd ∂Δ[1] :
        ((Δ[n] : SSet.{0}) ⊗ Δ[1]).Subcomplex).unionProd
      (Subcomplex.range (nerveMap (Join.inclLeft K (Fin 1)))) : SSet.{0}) ⟶ sectionSpace p F)
    (e₀ : nerve (K ⋆ Fin 1) ⟶ (((∂Δ[n]).unionProd ∂Δ[1] :
        ((Δ[n] : SSet.{0}) ⊗ Δ[1]).Subcomplex).unionProd
      (Subcomplex.range (nerveMap (Join.inclLeft K (Fin 1)))) : SSet.{0}))
    (he₀ : e₀ ≫ Subfunctor.ι _ = vertexIncl _ ((stdSimplex.obj₀Equiv.symm 0,
      stdSimplex.obj₀Equiv.symm 0) : ((Δ[n] : SSet.{0}) ⊗ Δ[1]) _⦋0⦌))
    (hg : IsPointwiseColimitCone (SSet.uliftFunctor.{u, 0}.map e₀ ≫ d)) :
    ∃ G : SSet.uliftFunctor.{u, 0}.obj (((Δ[n] : SSet.{0}) ⊗ Δ[1]) ⊗ nerve (K ⋆ Fin 1)) ⟶
        sectionSpace p F,
      SSet.uliftFunctor.{u, 0}.map (Subfunctor.ι _) ≫ G = d := by
  let j := Join.inclLeft K (Fin 1)
  let P : SSet.{0} := (Δ[n] : SSet.{0}) ⊗ Δ[1]
  let bP : P.Subcomplex := (∂Δ[n]).unionProd ∂Δ[1]
  let Z : (P ⊗ nerve (K ⋆ Fin 1)).Subcomplex :=
    bP.unionProd (Subcomplex.range (nerveMap j))
  let A : (X ⊗ P).Subcomplex := bP.preimage (snd X P)
  let D := A.unionProd (Subcomplex.range (nerveMap j))
  let ψ : (D : SSet.{0}) ⟶ X ⊗ (Z : SSet.{0}) :=
    lift (D.ι ≫ fst _ _ ≫ fst _ _)
      (Subcomplex.lift (D.ι ≫ snd X P ▷ nerve (K ⋆ Fin 1)) (by
        rintro m _ ⟨z, rfl⟩
        exact z.2.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩) fun h ↦ Or.inr ⟨h.1, trivial⟩))
  let s : NerveSection (D.ι ≫ fst (X ⊗ P) (nerve (K ⋆ Fin 1)) ≫ fst X P ≫ p) F :=
    (sectionOfMap d).pullback ψ
  have hv₀ : ∀ e : (Δ[1] : SSet.{0}) _⦋0⦌,
      e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := fun e ↦ by
    rw [boundary_obj_eq_univ 0 1]; trivial
  let π₀ : P _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨t, ht⟩ := exists_extension_firstVertex (A := A) (p := fst X P ≫ p) hF j
    (fun v ↦ Or.inl ⟨trivial, hv₀ _⟩) s fun m x _ hxA v hv φ hφ c h ↦ by
      obtain rfl : v = (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x.1, π₀) :=
        hv.trans (Prod.ext rfl (first_vertex_of_notMem_boundary hxA))
      let v₁ : X _⦋0⦌ := X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x.1
      let h' : (chain p v₁).right ⟶ c := h
      suffices e : constPush (s.pullback φ)
          (by rw [← Category.assoc, hφ]; exact vertexIncl_comp _) =
            (SSet.uliftFunctor.{u, 0}.map e₀ ≫ d) ≫ evalSpace v₁ by
        exact Eq.mpr (congrArg (fun q ↦ IsLeftExtendedMap j (q ≫ F.map h')) e)
          (by rw [Category.assoc]; exact hg v₁ c h')
      rw [← constPush_sectionOfMap _ v₁, sectionOfMap_comp]
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
      show (F.map _).app l ((sectionOfMap d).app (ψ.app l (φ.app l b))) = (F.map _).app l
        ((sectionOfMap d).app ((X ◁ e₀).app l ((vertexIncl (nerve (K ⋆ Fin 1)) v₁).app l b)))
      refine map_app_congr (sectionOfMap d) (x := ψ.app l (φ.app l b))
        (y := (X ◁ e₀).app l ((vertexIncl (nerve (K ⋆ Fin 1)) v₁).app l b)) ?_ _ _
          (eqToHom_trans _ _).symm
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hφ l) b
      have e' := ConcreteCategory.congr_hom (NatTrans.congr_app he₀ l) b
      let Q := ((X ⊗ P) ⊗ nerve (K ⋆ Fin 1)).obj l
      refine Prod.ext (congrArg (fun q : Q ↦ q.1.1) e) (Subtype.ext ?_)
      exact Eq.trans (congrArg (fun q : Q ↦ ((q.1.2, q.2) : (P ⊗ nerve (K ⋆ Fin 1)).obj l)) e :)
        e'.symm
  let θ : X ⊗ (P ⊗ nerve (K ⋆ Fin 1)) ⟶ (X ⊗ P) ⊗ nerve (K ⋆ Fin 1) := (α_ _ _ _).inv
  let T : NerveSection (fst X (P ⊗ nerve (K ⋆ Fin 1)) ≫ p) F := t.pullback θ
  have hT : SSet.uliftFunctor.{u, 0}.map Z.ι ≫ mapOfSection T = d := by
    refine Eq.trans ?_ (mapOfSection_sectionOfMap d)
    refine (mapOfSection_sectionOfMap _).symm.trans (congrArg mapOfSection ?_)
    rw [sectionOfMap_comp, sectionOfMap_mapOfSection]
    refine NerveSection.ext (funext fun m ↦ funext fun z ↦ ?_)
    exact ht ⟨((z.1, z.2.1.1), z.2.1.2),
      z.2.2.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩) fun h ↦ Or.inr ⟨h.1, trivial⟩⟩
  exact ⟨mapOfSection T, hT⟩

open SSet in
/-- Restriction of cocones under a pointwise colimit cone of sections to its base is a trivial
fibration. -/
theorem rlp_reindex_of_pointwise (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⟶ sectionSpace p F)
    (hg : IsPointwiseColimitCone g) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coconeSpace_o.reindex
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (Join.inclLeft K (Fin 1)))) g) := by
  let j := Join.inclLeft K (Fin 1)
  have := mono_uliftFunctor_map_nerveMap.{u} j fun _ _ e ↦ Join.left.inj e
  refine coconeSpace_o.rlp_reindex_of_extension _ g fun n a k k₀ k₁ ↦ ?_
  let R := Subcomplex.range (SSet.uliftFunctor.{u, 0}.map (nerveMap j))
  let U := R.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  let C := U.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have w := coconeEnds_compat U g a k k₀ k₁
  have hC := Subcomplex.unionProd.isPushout U (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let f : (C : SSet.{u}) ⟶ sectionSpace p F := hC.desc (coconeEnds g a) k w
  -- the point of the cylinder given by two simplices and a chain
  let pt : ∀ {m}, ((Δ[n] : SSet.{0}) ⊗ Δ[1]).obj m → (nerve (K ⋆ Fin 1)).obj m →
      ((SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⊗ Δ[n]) ⊗ Δ[1]).obj m := fun {m} y b ↦
    ((⟨b⟩, (stdSimplexUliftIso n).hom.app m ⟨y.1⟩), (stdSimplexUliftIso 1).hom.app m ⟨y.2⟩)
  have fk : ∀ {m} (z : (U : SSet.{u}).obj m) (e : (Δ[1] : SSet.{u}).obj m)
      (hz : ((z.1, e) : ((_ ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}).obj m) ∈ C.obj m),
      f.app m ⟨(z.1, e), hz⟩ = k.app m (z, e) := fun {m} z e hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inr_desc (coconeEnds g a) k w) m)
      ((z, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj m)
  have fe : ∀ {m} (p : ((_ ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}).obj m) (hp : p ∈ C.obj m)
      (he : p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m),
      f.app m ⟨p, hp⟩ = if stdSimplex.asOrderHom p.2 0 = 0 then g.app m p.1.1
        else a.app m p.1.2 := fun {m} p hp he ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc (coconeEnds g a) k w) m)
      ((p.1, ⟨p.2, he⟩) : ((_ ⊗ Δ[n]) ⊗ (∂Δ[1] : SSet.{u})).obj m)
  have up₁ : ∀ {m} {e : (Δ[1] : SSet.{0}).obj m},
      e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m →
      (stdSimplexUliftIso 1).hom.app m ⟨e⟩ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
    fun h ↦ h
  let P : SSet.{0} := (Δ[n] : SSet.{0}) ⊗ Δ[1]
  let bP : P.Subcomplex := (∂Δ[n]).unionProd ∂Δ[1]
  let Z : (P ⊗ nerve (K ⋆ Fin 1)).Subcomplex :=
    bP.unionProd (Subcomplex.range (nerveMap j))
  have memC : ∀ {m} (y : P.obj m) (b : (nerve (K ⋆ Fin 1)).obj m), (y, b) ∈ Z.obj m →
      pt y b ∈ C.obj m := by
    rintro m y b (⟨-, b', hb⟩ | ⟨hy, -⟩)
    · exact Or.inr ⟨Or.inr ⟨⟨⟨b'⟩, congrArg ULift.up hb⟩, trivial⟩, trivial⟩
    · exact hy.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩) fun h ↦ Or.inr ⟨Or.inl ⟨trivial, h.1⟩, trivial⟩
  let d' : SSet.uliftFunctor.{u, 0}.obj (Z : SSet.{0}) ⟶ sectionSpace p F :=
    { app m := ↾fun z ↦ f.app m ⟨pt z.down.1.1 z.down.1.2, memC _ _ z.down.2⟩
      naturality m m' l := ConcreteCategory.hom_ext _ _ fun z ↦
        (NatTrans.naturality_apply f l
          (⟨pt z.down.1.1 z.down.1.2, memC _ _ z.down.2⟩ : (C : SSet.{u}).obj m)) }
  have hv₀ : ∀ e : (Δ[1] : SSet.{0}) _⦋0⦌,
      e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := fun e ↦ by
    rw [boundary_obj_eq_univ 0 1]; trivial
  let π₀ : P _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  let e₀ : nerve (K ⋆ Fin 1) ⟶ (Z : SSet.{0}) :=
    Subcomplex.lift (vertexIncl _ π₀) (by
      rintro m _ ⟨b, rfl⟩
      exact Or.inr ⟨bP.map _ (Or.inl ⟨trivial, hv₀ _⟩), trivial⟩)
  have hd₀ : SSet.uliftFunctor.{u, 0}.map e₀ ≫ d' = g := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
    refine (fe _ _ (up₁ ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (hv₀ _)))).trans (if_pos ?_)
    rfl
  obtain ⟨G, hG'⟩ := exists_extension_coneBoundary hF d' e₀ (Subcomplex.lift_ι _ _) (hd₀.symm ▸ hg)
  let q : (SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⊗ Δ[n]) ⊗ Δ[1] ⟶
      SSet.uliftFunctor.{u, 0}.obj (P ⊗ nerve (K ⋆ Fin 1)) :=
    { app := fun m ↦ ↾fun z ↦ ⟨((((stdSimplexUliftIso n).inv.app m z.1.2).down,
        ((stdSimplexUliftIso 1).inv.app m z.2).down), z.1.1.down)⟩ }
  have hG : ∀ {m} (y : P.obj m) (b : (nerve (K ⋆ Fin 1)).obj m) (hz : (y, b) ∈ Z.obj m),
      G.app m ⟨(y, b)⟩ = f.app m ⟨pt y b, memC y b hz⟩ := fun {m} y b hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hG' m) ⟨⟨(y, b), hz⟩⟩
  refine ⟨q ≫ G, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b⟩, x⟩ ↦ ?_
    have he : ((stdSimplexUliftIso 1).inv.app m ((ι₀ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]).app m x).2).down ∈
        (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m :=
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (hv₀ (stdSimplex.obj₀Equiv.symm 0))
    refine (hG (_, _) b (Or.inr ⟨Or.inl ⟨trivial, he⟩, trivial⟩)).trans ?_
    exact (fe _ _ (up₁ he)).trans (if_pos rfl)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b⟩, x⟩ ↦ ?_
    have he : ((stdSimplexUliftIso 1).inv.app m ((ι₁ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]).app m x).2).down ∈
        (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m :=
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (hv₀ (stdSimplex.obj₀Equiv.symm 1))
    refine (hG (_, _) b (Or.inr ⟨Or.inl ⟨trivial, he⟩, trivial⟩)).trans ?_
    exact (fe _ _ (up₁ he)).trans (if_neg one_ne_zero)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨b⟩, x⟩, hz⟩, e⟩ ↦ ?_
    let y : P.obj m := (((stdSimplexUliftIso n).inv.app m x).down,
      ((stdSimplexUliftIso 1).inv.app m e).down)
    have hy : (y, b) ∈ Z.obj m := hz.elim
      (fun h ↦ Or.inr ⟨Or.inr ⟨h.2, trivial⟩, trivial⟩)
      fun ⟨⟨⟨b'⟩, hb⟩, _⟩ ↦ Or.inl ⟨trivial, b', congrArg ULift.down hb⟩
    exact (hG y b hy).trans (fk ⟨(⟨b⟩, x), hz⟩ e _)

/-- A pointwise colimit cone of sections is a colimit cone. -/
theorem isColimitCylinder_of_pointwise (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⟶ sectionSpace p F)
    (hg : IsPointwiseColimitCone g) :
    SSet.IsColimitCylinder (nerveCylinder K ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (JoinFill.joinCone K 0)) ≫ g)
      (g.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Join.right 0)⟩) :=
  have := quasicategory_sectionSpace (p := p) hF
  JoinFill.isColimitCylinder_joinCone_of_rlp g (rlp_reindex_of_pointwise hF g hg)

end Canon.NerveSection
