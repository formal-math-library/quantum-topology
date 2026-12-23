/-
Pointed actions over parameters that are reached from the empty family.
-/
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ArrowActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.InitialFamily
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.TrackExtension

/-!
# Pointed actions over parameters reached from the empty family

Let every parameter receive an edge from one over the empty family, and let a pointed action
push all families of algebra colours along all edges.  Then it is coCartesian along the units
out of the module colour: an acting object is the unit of the tensor product.  As the module
colour is initial, such actions extend along these units, so each of them is final (compare
Lurie, *Higher algebra*, 3.2.1.8).

## Main results

* `FieldTheoryResults.DefectTriple.isStronglyFinal_of_zero`.
* `FieldTheoryResults.DefectTriple.exists_pointedAction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat ChainFactorization
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E L V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q]
  {t : L ⟶ E} {N : Set (L _⦋1⦌)}

/-- An edge between values over the empty family is coCartesian. -/
theorem isCoCartesianEdge_of_zero {a b : V _⦋0⦌} (e : Edge a b) (ha : q.app _ a = NFin.pt 0)
    (hb : q.app _ b = NFin.pt 0) : IsCoCartesianEdge q e.edge := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have key : ∀ {v w : NFin.{u} _⦋0⦌} (f : Edge v w), v = NFin.pt 0 → w = NFin.pt 0 →
      f.edge = NFin.{u}.σ 0 (NFin.pt 0) := by
    rintro _ _ f rfl rfl
    exact congrArg Edge.edge (nerve.homEquiv.injective (funext fun i : Fin 0 => i.elim0) :
      f = Edge.id _)
  let ea : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌ := ⟨a, (vertex_mem_fibre_iff q _ _).2 ha⟩
  let eb : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌ := ⟨b, (vertex_mem_fibre_iff q _ _).2 hb⟩
  let e' : Edge ea eb := Edge.mk
    ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) (key (e.map q) ha hb)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have := quasicategory_fibre q (NFin.pt 0)
  obtain ⟨F, -, hF⟩ := (inferInstance : IsSymmetricMonoidal q).segal 0
  have := hF.2.1
  have he' : IsInvertibleEdge e' := hF.isInvertibleEdge_of_map e' (isInvertibleEdge_of_edge_eq
    (f := Edge.id ((Pi.lift F).app _ ea))
    (SSet.yonedaEquiv.symm.injective (Limits.Pi.hom_ext _ _ fun k => k.elim0))
    (isInvertibleEdge_id _))
  exact isCoCartesianEdge_of_isInvertibleEdge hq e (LocalizationExistence.isInvertibleEdge_app
    (fibre q (NFin.pt 0)).ι ((isInvertibleEdge_iff_edge e').1 he') :)

/-- The smash product with the empty family is empty. -/
theorem smashNFin_app_zero (a : NFin.{u} _⦋0⦌) :
    smashNFin.app (op ⦋0⦌) (a, NFin.pt.{u} 0) = NFin.pt 0 :=
  ComposableArrows.ext₀ rfl

/-- The units out of the module colour at the families of algebra colours give coCartesian
edges. -/
theorem isCoCartesianEdge_fromSmallModule_of_algebra
    {g : nerve SmallFamily.{u} ⊗ L ⟶ V} (hgq : g ≫ q = smallProj t p)
    (hg : IsPointedAction q N Set.univ g) (hN : ∀ l : L _⦋0⦌, L.σ 0 l ∈ N)
    (hzero : ∀ l : L _⦋0⦌, ∃ h₀, Nonempty (Edge h₀ l) ∧ p.app _ (t.app _ h₀) = NFin.pt 0)
    (x : SmallFamily.{u}) (hx : IsAlgebraFamily x.obj) (l : L _⦋0⦌) :
    IsCoCartesianEdge q (g.app _ (ComposableArrows.mk₁ (fromSmallModule x), L.σ 0 l)) := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨h₀, ⟨ε⟩, h0⟩ := hzero l
  let x₀ : SmallFamily.{u} :=
    ⟨dropModules.obj smallModule.{u}.obj, isSmall_dropModules smallModule.property⟩
  obtain ⟨f, -, -⟩ := existsUnique_fac_dropModules (fromSmallModule x).hom fun i hi =>
    Option.eq_none_iff_forall_ne_some.2 fun j hj =>
      hx j ((fromSmallModule x).hom.hom.1.1.mem_of_map_eq hi hj)
  let fe : Edge (X := nerve SmallFamily.{u}) (nerveEquiv.symm x₀) (nerveEquiv.symm x) :=
    nerve.edgeMk (ObjectProperty.homMk f : x₀ ⟶ x)
  have hpt : ∀ (y : SmallFamily.{u}),
      q.app (op ⦋0⦌) (g.app (op ⦋0⦌) ((nerveEquiv.symm y, h₀) :
        (nerve SmallFamily.{u} ⊗ L) _⦋0⦌)) = NFin.pt 0 := fun y => by
    refine (congrArg (fun ψ : _ ⟶ NFin.{u} =>
      ψ.app (op ⦋0⦌) ((nerveEquiv.symm y, h₀) : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌)) hgq).trans ?_
    change smashNFin.app (op ⦋0⦌) (_, p.app _ (t.app _ h₀)) = _
    rw [h0]
    exact smashNFin_app_zero _
  let T₁ := (pairCompStruct (Edge.CompStruct.idComp fe) (Edge.CompStruct.compId ε)).map g
  let T₂ := (pairCompStruct (Edge.CompStruct.compId fe) (Edge.CompStruct.idComp ε)).map g
  have hlong : IsCoCartesianEdge q (g.app _ (fe.edge, ε.edge)) :=
    (congrArg (IsCoCartesianEdge q) T₂.d₁).mp (IsCoCartesianEdge.long_of_triangle hq T₂.simplex
      ((congrArg (IsCoCartesianEdge q) T₂.d₂).mpr
        (isCoCartesianEdge_of_zero ((pairEdge fe (Edge.id h₀)).map g) (hpt x₀) (hpt x)))
      ((congrArg (IsCoCartesianEdge q) T₂.d₀).mpr (hg.2 x hx _ (Set.mem_univ _))))
  have hf : IsCoCartesianEdge q (g.app _ (fe.edge, L.σ 0 l)) :=
    (congrArg (IsCoCartesianEdge q) T₁.d₀).mp (IsCoCartesianEdge.second_of_triangle hq T₁.simplex
      ((congrArg (IsCoCartesianEdge q) T₁.d₂).mpr
        (hg.2 x₀ (isAlgebraFamily_dropModules _) _ (Set.mem_univ _)))
      ((congrArg (IsCoCartesianEdge q) T₁.d₁).mpr hlong))
  let d : smallModule.{u} ⟶ x₀ := ObjectProperty.homMk (toDropModules smallModule.obj)
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff d (ObjectProperty.homMk f : x₀ ⟶ x)
    (fromSmallModule x)).2 (isInitialSmallModule.hom_ext _ _)
  let T₃ := (pairCompStruct c (Edge.CompStruct.idComp (Edge.id l))).map g
  exact (congrArg (IsCoCartesianEdge q) T₃.d₁).mp (IsCoCartesianEdge.long_of_triangle hq T₃.simplex
    ((congrArg (IsCoCartesianEdge q) T₃.d₂).mpr
      (hg.1 _ _ (hN l) (isCoCartesianEdge_toSmallDrop smallModule)))
    ((congrArg (IsCoCartesianEdge q) T₃.d₀).mpr hf))

/-- The units out of the module colour give coCartesian edges. -/
theorem isCoCartesianEdge_fromSmallModule
    {g : nerve SmallFamily.{u} ⊗ L ⟶ V} (hgq : g ≫ q = smallProj t p)
    (hg : IsPointedAction q N Set.univ g) (hN : ∀ l : L _⦋0⦌, L.σ 0 l ∈ N)
    (hzero : ∀ l : L _⦋0⦌, ∃ h₀, Nonempty (Edge h₀ l) ∧ p.app _ (t.app _ h₀) = NFin.pt 0)
    (x : SmallFamily.{u}) (l : L _⦋0⦌) :
    IsCoCartesianEdge q (g.app _ (ComposableArrows.mk₁ (fromSmallModule x), L.σ 0 l)) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let k' : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌ := (nerveEquiv.symm x, l)
  let le := (pairEdge (nerve.edgeMk (fromSmallModule x)) (Edge.id l)).map g
  change IsCoCartesianEdge q le.edge
  have hbase : q.app _ (g.app _ k') = (smallProj t p).app _ k' :=
    congrArg (fun ψ : _ ⟶ NFin.{u} => ψ.app (op ⦋0⦌) k') hgq
  obtain ⟨φs, F, hF, hFe, hnone, hsome⟩ :=
    exists_smallTransports (t := t) (p := p) (q := q) k' hbase
  refine isCoCartesianEdge_of_transports hq le φs F hF hFe fun c => ?_
  rcases c with _ | c
  · let y : SmallFamily.{u} := ⟨dropModules.obj x.obj, isSmall_dropModules x.property⟩
    let d : x ⟶ y := ObjectProperty.homMk (toDropModules x.obj)
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (fromSmallModule x) d (fromSmallModule y)).2
      (isInitialSmallModule.hom_ext _ _)
    refine ⟨_, (pairEdge (nerve.edgeMk d) (Edge.id l)).map g,
      (pairEdge (nerve.edgeMk (fromSmallModule y)) (Edge.id l)).map g,
      hg.1 _ _ (hN l) (isCoCartesianEdge_toSmallDrop x), Eq.trans ?_ hnone.symm,
      isCoCartesianEdge_fromSmallModule_of_algebra hgq hg hN hzero y
        (isAlgebraFamily_dropModules _) l,
      HomotopyCategory.homMk_comp_homMk
        ((pairCompStruct s (Edge.CompStruct.idComp (Edge.id l))).map g).toTruncated⟩
    rw [cylinderEdge_comp, cylinderEdge_smallTracks]
    exact congrArg (fun ψ : _ ⟶ NFin.{u} => ψ.app (op ⦋1⦌) _) hgq
  · let m : x ⟶ smallModule.{u} := ObjectProperty.homMk (toModule x.obj c.down.2)
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (fromSmallModule x) m (𝟙 _)).2
      (isInitialSmallModule.hom_ext _ _)
    refine ⟨_, (pairEdge (nerve.edgeMk m) (Edge.id l)).map g,
      (pairEdge (nerve.edgeMk (𝟙 smallModule.{u})) (Edge.id l)).map g,
      hg.1 _ _ (hN l) (isCoCartesianEdge_smallPointEdge k' c), Eq.trans ?_ (hsome c).symm, ?_,
      HomotopyCategory.homMk_comp_homMk
        ((pairCompStruct s (Edge.CompStruct.idComp (Edge.id l))).map g).toTruncated⟩
    · exact (congrArg (fun ψ : _ ⟶ NFin.{u} => ψ.app (op ⦋1⦌) (smallPointEdge k' c).edge)
        hgq).trans (smallProj_smallPointEdge t p k' c)
    · rw [nerve.edgeMk_id]
      exact (congrArg (IsCoCartesianEdge q)
        (σ_naturality_apply g 0 (nerveEquiv.symm smallModule.{u}, l))).mpr
          (isCoCartesianEdge_σ hq.1 _)

/-- A chain at the module colour is constant. -/
theorem eq_const_smallModule {A : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (y : (nerve SmallFamily.{u}).obj d) (a : A.obj d)
    (h : ∀ i, (y : ComposableArrows SmallFamily.{u} d.unop.len).obj i = smallModule) :
    y = (SSet.const (nerveEquiv.symm smallModule.{u}) : A ⟶ nerve SmallFamily.{u}).app d a := by
  refine CategoryTheory.Functor.ext h fun i j φ => ?_
  have : Subsingleton ((y : ComposableArrows SmallFamily.{u} d.unop.len).obj i ⟶
      (y : ComposableArrows SmallFamily.{u} d.unop.len).obj j) :=
    (h i).symm ▸ ⟨fun _ _ => isInitialSmallModule.hom_ext _ _⟩
  exact Subsingleton.elim _ _

/-- The units out of the module colour, as a natural transformation. -/
def fromSmallModuleNatTrans :
    (Functor.const SmallFamily.{u}).obj smallModule.{u} ⟶ 𝟭 SmallFamily.{u} where
  app := fromSmallModule
  naturality _ _ _ := isInitialSmallModule.hom_ext _ _

/-- The homotopy of the pairs along the units out of the module colour. -/
def unitTracks (L : SSet.{u}) :
    (nerve SmallFamily.{u} ⊗ L) ⊗ Δ[1] ⟶ nerve SmallFamily.{u} ⊗ L :=
  lift (fst _ _ ▷ _ ≫ InfinityCat.nerveHomotopy fromSmallModuleNatTrans.{u}) (fst _ _ ≫ snd _ _)

/-- The units start at the module colour. -/
theorem ι₀_unitTracks : ι₀ ≫ unitTracks L = snd _ _ ≫ smallModuleLine L := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
  exact congrArg (fun φ => φ.app d w.1)
    ((InfinityCat.ι₀_nerveHomotopy fromSmallModuleNatTrans.{u}).trans
      (InfinityCat.nerveMap_const smallModule))

/-- The units end at the identity. -/
theorem ι₁_unitTracks : ι₁ ≫ unitTracks L = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
  exact congrArg (fun φ => φ.app d w.1)
    (InfinityCat.ι₁_nerveHomotopy fromSmallModuleNatTrans.{u})

/-- The units keep the module colour. -/
theorem smallModuleLine_unitTracks :
    smallModuleLine L ▷ _ ≫ unitTracks L = fst _ _ ≫ smallModuleLine L := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨l, b⟩ => ?_
  refine Prod.ext (eq_const_smallModule _ l fun i => ?_) rfl
  change (InfinityCat.transformationFunctor fromSmallModuleNatTrans.{u}).obj
    (stdSimplex.asOrderHom b i, smallModule) = smallModule
  generalize stdSimplex.asOrderHom b i = j
  fin_cases j <;> rfl

/-- The track of the units at a pair. -/
theorem unitTracks_app (y : SmallFamily.{u}) (l : L _⦋0⦌) :
    (unitTracks L).app (op ⦋1⦌) ((nerve SmallFamily.{u} ⊗ L).σ 0 (nerveEquiv.symm y, l),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      (ComposableArrows.mk₁ (fromSmallModule y), L.σ 0 l) :=
  Prod.ext (ComposableArrows.ext₁ rfl rfl (isInitialSmallModule.hom_ext _ _)) rfl

/-- The base of the module colour is the base of the parameters. -/
theorem smallModuleLine_smallProj : smallModuleLine L ≫ smallProj t p = t ≫ p := by
  refine Eq.trans ?_ (congrArg (t ≫ ·) (smallModule_comp_smashProj p))
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun l => ?_
  rfl

/-- **Extension along the units.** Families of pointed actions on the boundary of a simplex extend
to the simplex. -/
theorem exists_extension_of_zero (B : E ⟶ V) (hB : B ≫ q = p) (hN : ∀ l : L _⦋0⦌, L.σ 0 l ∈ N)
    (hzero : ∀ l : L _⦋0⦌, ∃ h₀, Nonempty (Edge h₀ l) ∧ p.app _ (t.app _ h₀) = NFin.pt 0)
    (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ (pointedActions p q t N Set.univ B : SSet.{u})) :
    ∃ τ : Δ[n + 1] ⟶ (pointedActions p q t N Set.univ B : SSet.{u}), ∂Δ[n + 1].ι ≫ τ = σ := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  let C := pointedActions p q t N Set.univ B
  let P := nerve SmallFamily.{u}
  let X : SSet.{u} := P ⊗ L
  let u₀ : X ⟶ NFin.{u} := smallProj t p
  let T : SSet.{u} := Δ[n + 1]
  let bd : T.Subcomplex := ∂Δ[n + 1]
  have hbd : ∀ s : T _⦋0⦌, s ∈ bd.obj (op ⦋0⦌) := fun s => by
    obtain ⟨i, rfl⟩ := (stdSimplex.obj₀Equiv (n := n + 1)).symm.surjective s
    exact (boundaryVertex n i).2
  let g : X ⊗ (bd : SSet.{u}) ⟶ V := uncurry (σ ≫ C.ι)
  have hg : g = X ◁ σ ≫ uncurry C.ι := uncurry_natural_left _ _
  have hgq : g ≫ q = fst _ _ ≫ u₀ := by
    rw [hg, Category.assoc]
    exact (congrArg (X ◁ σ ≫ ·) uncurry_relativeSections_comp).trans (whiskerLeft_fst_assoc _ _ _)
  have hgB : smallModuleLine L ▷ _ ≫ g = fst _ _ ≫ t ≫ B := by
    rw [hg, ← Category.assoc, ← whisker_exchange, Category.assoc]
    exact (congrArg (L ◁ σ ≫ ·) whiskerRight_uncurry_relativeSections).trans
      (whiskerLeft_fst_assoc _ _ _)
  let A : X.Subcomplex := Subcomplex.range (smallModuleLine L)
  let a : (A : SSet.{u}) ⊗ T ⟶ V := fst _ _ ≫ A.ι ≫ snd _ _ ≫ t ≫ B
  have hga : A.ι ▷ _ ≫ g = (A : SSet.{u}) ◁ bd.ι ≫ a := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
    obtain ⟨⟨_, ⟨l, rfl⟩⟩, s⟩ := w
    exact congrArg (fun φ => φ.app d (l, s)) hgB
  let W₀ : (X ⊗ T).Subcomplex := A.unionProd bd
  let g₀ : (W₀ : SSet.{u}) ⟶ V := (Subcomplex.unionProd.isPushout A bd).desc g a hga
  have hg₁ : Subcomplex.unionProd.ι₁ A bd ≫ g₀ = g := IsPushout.inl_desc _ _ _ _
  have hg₂ : Subcomplex.unionProd.ι₂ A bd ≫ g₀ = a := IsPushout.inr_desc _ _ _ _
  have hg₀q : g₀ ≫ q = W₀.ι ≫ fst _ _ ≫ u₀ := by
    apply (Subcomplex.unionProd.isPushout A bd).hom_ext
    · rw [reassoc_of% hg₁, hgq, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
    · rw [reassoc_of% hg₂, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc]
      simp only [a, Category.assoc, hB]
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
      obtain ⟨⟨_, ⟨l, rfl⟩⟩, s⟩ := w
      exact (congrArg (fun φ => φ.app d l) smallModuleLine_smallProj).symm
  let H : (X ⊗ T) ⊗ Δ[1] ⟶ X ⊗ T :=
    lift (fst _ _ ▷ _ ≫ unitTracks L) (fst _ _ ≫ snd _ _)
  let r₀ : X ⊗ T ⟶ X ⊗ T := lift (fst _ _ ≫ snd _ _ ≫ smallModuleLine L) (snd _ _)
  have hr : Subcomplex.range r₀ ≤ W₀ := by
    rintro d _ ⟨w, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨w.1.2, rfl⟩)
  have hH₀ : Subcomplex.range (W₀.ι ▷ Δ[1] ≫ H) ≤ W₀ := by
    rintro d _ ⟨⟨⟨⟨x, s⟩, hw⟩, b⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hw with h | h
    · exact Or.inl h
    · obtain ⟨l, rfl⟩ := h
      exact Or.inr ⟨l, (congrArg (fun φ => φ.app d (l, b)) smallModuleLine_unitTracks).symm⟩
  have h₀ : ι₀ ≫ H = Subcomplex.lift r₀ hr ≫ W₀.ι := by
    rw [Subcomplex.lift_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
    exact congrArg (fun φ => φ.app d w.1) (ι₀_unitTracks (L := L))
  have h₁ : ι₁ ≫ H = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
    exact congrArg (fun φ => φ.app d w.1) (ι₁_unitTracks (L := L))
  have hgc : ∀ k : (W₀ : SSet.{u}) _⦋0⦌, IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (SSet.const k) (𝟙 Δ[1]) ≫ Subcomplex.lift _ hH₀ ≫ g₀)) := by
    rintro ⟨⟨⟨x, l⟩, s⟩, hk⟩
    let s' : (bd : SSet.{u}) _⦋0⦌ := ⟨s, hbd s⟩
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective x
    have hmem := relativeSections_vertex (σ.app _ s')
    have h := isCoCartesianEdge_fromSmallModule hmem.2 hmem.1 hN hzero y l
    have e : SSet.yonedaEquiv
        (lift (SSet.const (⟨((nerveEquiv.symm y, l), s), hk⟩ : (W₀ : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫
          Subcomplex.lift _ hH₀) =
        (Subcomplex.unionProd.ι₁ A bd).app (op ⦋1⦌)
          ((ComposableArrows.mk₁ (fromSmallModule y), L.σ 0 l), (bd : SSet.{u}).σ 0 s') := by
      have hu : SSet.yonedaEquiv
          (lift (SSet.const (⟨((nerveEquiv.symm y, l), s), hk⟩ : (W₀ : SSet.{u}) _⦋0⦌))
            (𝟙 (Δ[1] : SSet.{u}))) = ((W₀ : SSet.{u}).σ 0 ⟨((nerveEquiv.symm y, l), s), hk⟩,
              SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) :=
        Prod.ext (InfinityCat.const_app_one (A := (Δ[1] : SSet.{u})) (K := (W₀ : SSet.{u}))
          ⟨((nerveEquiv.symm y, l), s), hk⟩ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) rfl
      rw [SSet.yonedaEquiv_comp, hu]
      exact Subtype.ext (Prod.ext (unitTracks_app y l) rfl)
    rw [← Category.assoc, SSet.yonedaEquiv_comp, e]
    refine (congrArg (IsCoCartesianEdge q) ?_).mp h
    refine Eq.trans ?_ (congrArg (fun φ : _ ⟶ V => φ.app (op ⦋1⦌)
      ((ComposableArrows.mk₁ (fromSmallModule y), L.σ 0 l), (bd : SSet.{u}).σ 0 s')) hg₁).symm
    rw [hg]
    exact congrArg (fun w => (uncurry C.ι).app (op ⦋1⦌)
      ((ComposableArrows.mk₁ (fromSmallModule y), L.σ 0 l), w))
        ((InfinityCat.const_app_one (A := X) _ _).trans (σ_naturality_apply σ 0 s').symm)
  obtain ⟨G, hGq, hGi, -⟩ := exists_extension_along_tracks hq (fst _ _ ≫ u₀) W₀.ι
    (Subcomplex.lift r₀ hr) H (Subcomplex.lift _ hH₀) h₀ h₁ (Subcomplex.lift_ι _ _) g₀ hg₀q hgc
  have hv : G ≫ q = fst _ _ ≫ smallProj t p := hGq
  have hG₁ : X ◁ bd.ι ≫ G = g := by
    rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hGi, hg₁]
  refine ⟨Subcomplex.lift (curry G) (range_curry_le_relativeSections G hv ?_ fun s => ?_), ?_⟩
  · have e : smallModuleLine L ▷ T = Subcomplex.lift (smallModuleLine L) le_rfl ▷ T ≫
        Subcomplex.unionProd.ι₂ A bd ≫ W₀.ι := by
      rw [Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight, Subcomplex.lift_ι]
    rw [e, Category.assoc, Category.assoc, hGi, hg₂]
    rfl
  · have e : lift (𝟙 X) (SSet.const s) ≫ G =
        lift (𝟙 X) (SSet.const (σ.app _ ⟨s, hbd s⟩)) ≫ uncurry C.ι := by
      rw [show lift (𝟙 X) (SSet.const s) =
          lift (𝟙 X) (SSet.const (⟨s, hbd s⟩ : (bd : SSet.{u}) _⦋0⦌)) ≫ X ◁ bd.ι by
        refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
        simp only [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc]
        exact (SSet.const_comp (⟨s, hbd s⟩ : (bd : SSet.{u}) _⦋0⦌) bd.ι).symm]
      rw [Category.assoc, hG₁, hg, ← Category.assoc]
      refine congrArg (· ≫ uncurry C.ι) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      simp only [Category.assoc, whiskerLeft_snd, lift_snd]
      exact SSet.const_comp _ _
    change IsPointedAction q N Set.univ _
    rw [e]
    exact (relativeSections_vertex _).1
  · rw [← cancel_mono C.ι, Category.assoc, Subcomplex.lift_ι, ← curry_natural_left]
    exact (congrArg curry hG₁).trans (curry_uncurry _)

/-- **Pointed actions over parameters reached from the empty family are final.** -/
theorem isStronglyFinal_of_zero (B : E ⟶ V) (hB : B ≫ q = p) (hN : ∀ l : L _⦋0⦌, L.σ 0 l ∈ N)
    (hzero : ∀ l : L _⦋0⦌, ∃ h₀, Nonempty (Edge h₀ l) ∧ p.app _ (t.app _ h₀) = NFin.pt 0)
    (z : (pointedActions p q t N Set.univ B : SSet.{u}) _⦋0⦌) : IsStronglyFinal z :=
  fun n σ _ => exists_extension_of_zero B hB hN hzero n σ

/-- **There is a pointed action over any parameters**: the unit of the tensor product acts. -/
theorem exists_pointedAction (B : E ⟶ V) (hB : B ≫ q = p)
    (hBN : ∀ l ∈ N, IsCoCartesianEdge q (B.app _ (t.app _ l))) :
    Nonempty ((pointedActions p q t N Set.univ B : SSet.{u}) _⦋0⦌) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let X : SSet.{u} := nerve SmallFamily.{u} ⊗ L
  let A : X.Subcomplex := Subcomplex.range (smallModuleLine L)
  have hr : Subcomplex.range (snd _ _ ≫ smallModuleLine L : X ⟶ X) ≤ A := by
    rintro d _ ⟨w, rfl⟩
    exact ⟨w.2, rfl⟩
  have hH₀ : Subcomplex.range (A.ι ▷ Δ[1] ≫ unitTracks L) ≤ A := by
    rintro d _ ⟨⟨⟨_, ⟨l, rfl⟩⟩, b⟩, rfl⟩
    exact ⟨l, (congrArg (fun φ => φ.app d (l, b)) smallModuleLine_unitTracks).symm⟩
  have hgq : (A.ι ≫ snd _ _ ≫ t ≫ B) ≫ q = A.ι ≫ smallProj t p := by
    simp only [Category.assoc, hB]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨_, ⟨l, rfl⟩⟩ => ?_
    exact (congrArg (fun φ => φ.app d l) smallModuleLine_smallProj).symm
  have hdeg : ∀ l : L _⦋0⦌, IsCoCartesianEdge q (B.app _ (t.app _ (L.σ 0 l))) := fun l => by
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_σ hq.1 (B.app _ (t.app _ l)))
    rw [σ_naturality_apply, σ_naturality_apply]
  obtain ⟨a, haq, haA, hac⟩ := exists_extension_along_tracks hq (smallProj t p) A.ι
    (Subcomplex.lift _ hr) (unitTracks L) (Subcomplex.lift _ hH₀)
    (ι₀_unitTracks.trans (Subcomplex.lift_ι _ hr).symm) ι₁_unitTracks (Subcomplex.lift_ι _ _)
    (A.ι ≫ snd _ _ ≫ t ≫ B) hgq (fun ⟨k, hk⟩ => by
      obtain ⟨l, rfl⟩ := hk
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hdeg l)
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (fun e => B.app (op ⦋1⦌) (t.app (op ⦋1⦌) e))
        (congrArg (fun w => w.2) (InfinityCat.const_app_one (A := (Δ[1] : SSet.{u}))
          ((smallModuleLine L).app _ l) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))))
  have hunit : ∀ (e : (nerve SmallFamily.{u}) _⦋1⦌) (l : L _⦋0⦌),
      IsCoCartesianEdge q (a.app _ (e, L.σ 0 l)) := fun e l => hac _ (hdeg l)
  have hM : ∀ (x : SmallFamily.{u}), IsAlgebraFamily x.obj → ∀ (l : L _⦋1⦌),
      IsCoCartesianEdge q (a.app _ ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm x), l)) := by
    intro x hx l
    let x₀ : SmallFamily.{u} :=
      ⟨dropModules.obj smallModule.{u}.obj, isSmall_dropModules smallModule.property⟩
    obtain ⟨f, -, -⟩ := existsUnique_fac_dropModules (fromSmallModule x).hom fun i hi =>
      Option.eq_none_iff_forall_ne_some.2 fun j hj =>
        hx j ((fromSmallModule x).hom.hom.1.1.mem_of_map_eq hi hj)
    let fe : Edge (X := nerve SmallFamily.{u}) (nerveEquiv.symm x₀) (nerveEquiv.symm x) :=
      nerve.edgeMk (ObjectProperty.homMk f : x₀ ⟶ x)
    let le := Edge.mk' l
    have hpt : ∀ v : L _⦋0⦌, q.app (op ⦋0⦌) (a.app (op ⦋0⦌)
        ((nerveEquiv.symm x₀, v) : X _⦋0⦌)) = NFin.pt 0 := fun v => by
      refine (congrArg (fun ψ : _ ⟶ NFin.{u} =>
        ψ.app (op ⦋0⦌) ((nerveEquiv.symm x₀, v) : X _⦋0⦌)) haq).trans ?_
      change smashNFin.app (op ⦋0⦌) (smallEnvelope.app _ (nerveEquiv.symm x₀), _) = _
      have : IsEmpty (SplitFamily.AlgebraPoint smallModule.{u}.obj) :=
        ⟨fun i => i.2 (Set.mem_univ _)⟩
      rw [show smallEnvelope.app (op ⦋0⦌) (nerveEquiv.symm x₀) = NFin.pt 0 from
        ComposableArrows.ext₀ (congrArg FinPtd.of Fintype.card_eq_zero)]
      exact ComposableArrows.ext₀ (congrArg FinPtd.of (Nat.zero_mul _))
    let T₁ := (pairCompStruct (Edge.CompStruct.idComp fe) (Edge.CompStruct.compId le)).map a
    let T₂ := (pairCompStruct (Edge.CompStruct.compId fe) (Edge.CompStruct.idComp le)).map a
    have hlong : IsCoCartesianEdge q (a.app _ (fe.edge, l)) :=
      (congrArg (IsCoCartesianEdge q) T₁.d₁).mp (IsCoCartesianEdge.long_of_triangle hq.1 T₁.simplex
        ((congrArg (IsCoCartesianEdge q) T₁.d₂).mpr
          (isCoCartesianEdge_of_zero ((pairEdge (Edge.id _) le).map a) (hpt _) (hpt _)))
        ((congrArg (IsCoCartesianEdge q) T₁.d₀).mpr (hunit _ _)))
    exact (congrArg (IsCoCartesianEdge q) T₂.d₀).mp
      (IsCoCartesianEdge.second_of_triangle hq.1 T₂.simplex
        ((congrArg (IsCoCartesianEdge q) T₂.d₂).mpr (hunit _ _))
        ((congrArg (IsCoCartesianEdge q) T₂.d₁).mpr hlong))
  refine ⟨(Subcomplex.lift (curry (fst X (Δ[0] : SSet.{u}) ≫ a))
    (range_curry_le_relativeSections _ ?_ ?_ fun v => ?_)).app _
      (stdSimplex.obj₀Equiv.symm (0 : Fin 1))⟩
  · exact (Category.assoc _ _ _).trans (congrArg (fst X _ ≫ ·) haq)
  · rw [whiskerRight_fst_assoc]
    refine congrArg (fst L _ ≫ ·) ?_
    exact congrArg (Subcomplex.lift (smallModuleLine L) le_rfl ≫ ·) haA
  · rw [lift_fst_assoc, Category.id_comp]
    exact ⟨fun e l hl _ => hac _ (hBN l hl), fun x hx l _ => hM x hx l⟩

end FieldTheoryResults.DefectTriple

end
