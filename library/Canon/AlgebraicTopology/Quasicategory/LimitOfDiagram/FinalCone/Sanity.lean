import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.FinalCone
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.Sanity
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.SliceOver.Sanity
import Canon.InfinityCat.ConeLeg.Sanity
import Canon.Lemmas.InfinityCat.Limits.ConeSpace

/-!
# Tests for the cones over a diagram in the two forms

* The map from the objects of `A/F` to the cones of `SSet.coneSpace F` keeps the apex, the natural
  transformation and its components, the legs, and it is bijective.  An edge of `A/F` is a morphism
  of cones.
* For a functor `P` between categories the cones of `P` are the objects of the slice over the nerve
  of `P`, with the same apex and legs in both forms.  The final objects of this slice are the limits
  of `P`, and these are the limits in the sense of the library.
* For a diagram of any shape in a preorder the final objects of the slice are the limits in the
  sense of the library.
-/

namespace ComparisonTheorems.LimitOfDiagram

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite InfinityFoundations InfinityFoundations.MappingSpaceSanity NerveConeConverse
  HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic

variable {I A C : SSet.{u}} {F : I ⟶ A}

/-- The cone has the same apex. -/
theorem coneApex_toConeOver (c : (sliceOverDiagram F) _⦋0⦌) :
    SSet.coneApex (toConeOver c) = apex c :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (SSet.yonedaEquiv_const _))

/-- The cone has the same legs. -/
theorem coneLegs_toConeOver (c : (sliceOverDiagram F) _⦋0⦌) :
    SSet.coneLegs (toConeOver c) = SSet.diagramVertex (legs c) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _))

/-- The natural transformation of the cone is the same. -/
theorem coneCylinder_toConeOver (c : (sliceOverDiagram F) _⦋0⦌) :
    InfinityCat.coneCylinder (toConeOver c) = homotopy c := by
  have e : lift (𝟙 I) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫
      lift (snd (I ⊗ Δ[0]) Δ[1]) (fst (I ⊗ Δ[0]) Δ[1]) ≫ Δ[1] ◁ fst I Δ[0] ≫ (β_ Δ[1] I).hom =
        𝟙 _ := by
    ext n x <;> rfl
  have h : uncurry (uncurry (SSet.yonedaEquiv.symm (toConeOver c) ≫ pullback.fst _ _)) =
      Δ[1] ◁ fst I Δ[0] ≫ (β_ Δ[1] I).hom ≫ homotopy c := by
    refine (congrArg (fun t => uncurry (uncurry (t ≫ _))) (Equiv.symm_apply_apply _ _)).trans ?_
    refine (congrArg (fun t => uncurry (uncurry t)) (pullback.lift_fst _ _ _)).trans ?_
    refine (congrArg (fun t => uncurry (uncurry t)) (SSet.const_diagramVertex _ _)).trans ?_
    refine (congrArg uncurry (uncurry_curry _)).trans ?_
    exact (uncurry_natural_left _ _).trans (congrArg (Δ[1] ◁ fst I Δ[0] ≫ ·) (uncurry_curry _))
  refine (congrArg (fun t => _ ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) ≫ t) h).trans ?_
  simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ homotopy c) e

/-- A cone of the cone space is determined by its apex and its natural transformation. -/
theorem coneOver_ext {w w' : SSet.ConeOver F} (ha : SSet.coneApex w = SSet.coneApex w')
    (hc : InfinityCat.coneCylinder w = InfinityCat.coneCylinder w') : w = w' := by
  have e (v : SSet.ConeOver F) : InfinityCat.coneSpaceCylinder (SSet.yonedaEquiv.symm v) =
      fst I Δ[0] ▷ Δ[1] ≫ InfinityCat.coneCylinder v := by
    have h : fst I Δ[0] ▷ Δ[1] ≫
        lift (𝟙 I) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] = 𝟙 _ := by
      rw [← comp_whiskerRight, comp_lift, Category.comp_id, SSet.comp_const,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (snd I Δ[0]), lift_fst_snd,
        id_whiskerRight]
    rw [InfinityCat.coneCylinder, ← Category.assoc, h, Category.id_comp]
  apply SSet.yonedaEquiv.symm.injective
  refine InfinityCat.coneSpace_hom_ext (by rw [e, e, hc]) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ha

/-- An object of `A/F` is determined by its apex and its homotopy, which can be any homotopy from
the constant map at the apex to `F`. -/
theorem existsUnique_apex_homotopy (a : A _⦋0⦌) (h : I ⊗ Δ[1] ⟶ A)
    (h₀ : SSet.ι₀ ≫ h = SSet.const a) (h₁ : SSet.ι₁ ≫ h = F) :
    ∃! c : (sliceOverDiagram F) _⦋0⦌, apex c = a ∧ homotopy c = h := by
  have key (c : (sliceOverDiagram F) _⦋0⦌) :
      homotopy c = h ↔ edge c = SSet.yonedaEquiv (curry h) :=
    ⟨fun e => by rw [← e, homotopy, curry_uncurry, Equiv.apply_symm_apply],
      fun e => by rw [homotopy, e, Equiv.symm_apply_apply, uncurry_curry]⟩
  simp only [key]
  exact existsUnique_cone_of_homotopy a h h₀ h₁

/-- Every cone of the cone space is the cone of exactly one object of `A/F`. -/
theorem bijective_toConeOver (F : I ⟶ A) :
    Function.Bijective (toConeOver : (sliceOverDiagram F) _⦋0⦌ → SSet.ConeOver F) := by
  refine ⟨fun c d h => ?_, fun w => ?_⟩
  · refine (existsUnique_apex_homotopy _ _ (ι₀_homotopy d) (ι₁_homotopy d)).unique ⟨?_, ?_⟩
      ⟨rfl, rfl⟩
    · rw [← coneApex_toConeOver, h, coneApex_toConeOver]
    · rw [← coneCylinder_toConeOver, h, coneCylinder_toConeOver]
  · obtain ⟨c, ⟨ha, hh⟩, -⟩ := existsUnique_apex_homotopy (SSet.coneApex w)
      (InfinityCat.coneCylinder w) (InfinityCat.ι₀_coneCylinder w) (InfinityCat.ι₁_coneCylinder w)
    exact ⟨c, coneOver_ext ((coneApex_toConeOver c).trans ha)
      ((coneCylinder_toConeOver c).trans hh)⟩

/-! ### The edges of the slice -/

/-- Evaluating a transposed map. -/
theorem ev_curry_app {K X Y : SSet.{u}} (g : K ⊗ Y ⟶ X) {n : ℕ} (k : K _⦋n⦌) (y : Y _⦋n⦌) :
    ((ihom.ev K).app X).app (op ⦋n⦌) (k, (curry g).app _ y) = g.app _ (k, y) :=
  (congrArg (fun w => w.app (op ⦋n⦌) (k, y)) (uncurry_eq (curry g))).symm.trans
    (congrArg (fun w => w.app (op ⦋n⦌) (k, y)) (uncurry_curry g))

/-- The leg at an object `i` of `I` of the cone of an object of `A/F` is the component at `i` of the
natural transformation that this object is. -/
theorem coneLeg_toConeOver (c : (sliceOverDiagram F) _⦋0⦌) (i : I _⦋0⦌) :
    (InfinityCat.coneLeg (toConeOver c) i).edge = ((ihom.ev I).app A).app (op ⦋1⦌) (I.σ 0 i,
      coneOver ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ c)) := by
  let l : I ⟶ (ihom Δ[1]).obj A := legs c
  have h : ((ihom.ev I).app ((ihom Δ[1]).obj A)).app (op ⦋0⦌)
      (i, SSet.coneLegs (toConeOver c)) = l.app _ i := by
    rw [coneLegs_toConeOver]
    exact SSet.InitialVertex.ev_diagramVertex _ i
  have h' : ((ihom (Δ[1] : SSet.{u})).obj A).σ 0 (l.app _ i) = l.app _ (I.σ 0 i) :=
    (SSet.σ_naturality_apply l 0 i).symm
  refine (congrArg (fun z => ((ihom.ev (Δ[1] : SSet.{u})).app A).app (op ⦋1⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), z)) ((congrArg _ h).trans h')).trans ?_
  refine (ev_curry_app _ _ _).trans ?_
  have h₁ : (homotopy c).app (op ⦋1⦌) (I.σ 0 i, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      ((ihom.ev I).app A).app (op ⦋1⦌) (I.σ 0 i, (SSet.yonedaEquiv.symm (edge c)).app _
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) :=
    congrArg (fun w => w.app (op ⦋1⦌) (I.σ 0 i, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
      (uncurry_eq (SSet.yonedaEquiv.symm (edge c)))
  refine Eq.trans h₁ (congrArg (fun z => ((ihom.ev I).app A).app (op ⦋1⦌) (I.σ 0 i, z)) ?_)
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rfl

/-- The triangle that an edge of the slice over an object is has for two of its sides the ends of
this edge. -/
theorem δ_coneOver {x : C _⦋0⦌} (s : (SSet.sliceOverVertex x) _⦋1⦌) (k : Fin 2) :
    C.δ (n := 1) k.castSucc (coneOver s) = coneOver ((SSet.sliceOverVertex x).δ k s) := by
  refine congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ => C.map f.op (coneOver s)) ?_
  refine Eq.trans ?_ (tensorHomOf_eq_addTop (SimplexCategory.δ k)).symm
  ext j : 3
  fin_cases k <;> fin_cases j <;> rfl

/-- The third side of this triangle is the image of the edge. -/
theorem δ_two_coneOver {x : C _⦋0⦌} (s : (SSet.sliceOverVertex x) _⦋1⦌) :
    C.δ (n := 1) 2 (coneOver s) = (Export.sliceOverVertexForget x).app _ s := by
  refine Eq.trans ?_ (coneOver_base s).symm
  rw [inl'_over]
  rfl

/-- The triangle of `Hom(I, A)` that an edge of `A/F` is. -/
noncomputable def triangle (e : (sliceOverDiagram F) _⦋1⦌) : ((ihom I).obj A) _⦋2⦌ :=
  coneOver ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ e)

/-- Two sides of the triangle are the natural transformations of the ends of the edge. -/
theorem δ_triangle (e : (sliceOverDiagram F) _⦋1⦌) (k : Fin 2) :
    ((ihom I).obj A).δ k.castSucc (triangle e) = LimitOfDiagram.edge ((sliceOverDiagram F).δ k e) :=
  (δ_coneOver _ k).trans (congrArg coneOver (SSet.δ_naturality_apply _ k e).symm)

/-- The third side is the image of the edge in `A`, as an edge of constant diagrams. -/
theorem δ_two_triangle (e : (sliceOverDiagram F) _⦋1⦌) : ((ihom I).obj A).δ 2 (triangle e) =
    (SSet.constDiagram I A).app _ ((pullback.snd _ _ : sliceOverDiagram F ⟶ A).app _ e) :=
  (δ_two_coneOver _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := Export.sliceOverVertexForget (SSet.diagramVertex F)) (g := SSet.constDiagram I A))
      (op ⦋1⦌)) e)

/-- An edge of `A/F` is a morphism of cones: for every object `i` of `I` there is a triangle in `A`
with sides the image of the edge and the legs at `i` of its ends. -/
theorem exists_triangle (e : (sliceOverDiagram F) _⦋1⦌) (i : I _⦋0⦌) :
    ∃ z : A _⦋2⦌, A.δ 2 z = (pullback.snd _ _ : sliceOverDiagram F ⟶ A).app _ e ∧
      A.δ 0 z = (InfinityCat.coneLeg (toConeOver ((sliceOverDiagram F).δ 0 e)) i).edge ∧
      A.δ 1 z = (InfinityCat.coneLeg (toConeOver ((sliceOverDiagram F).δ 1 e)) i).edge := by
  let ev (r : ((ihom I).obj A) _⦋1⦌) : A _⦋1⦌ := ((ihom.ev I).app A).app (op ⦋1⦌) (I.σ 0 i, r)
  have hi (j : Fin 3) : I.δ j (I.σ 0 (I.σ 0 i)) = I.σ 0 i := by
    simp only [SimplicialObject.δ_def, SimplicialObject.σ_def, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => I.map f.op i) (Subsingleton.elim _ _)
  have h (j : Fin 3) : A.δ j (((ihom.ev I).app A).app (op ⦋2⦌) (I.σ 0 (I.σ 0 i), triangle e)) =
      ev (((ihom I).obj A).δ j (triangle e)) :=
    (δ_app _ j _).trans (congrArg (((ihom.ev I).app A).app (op ⦋1⦌)) (Prod.ext (hi j) rfl))
  refine ⟨_, (h 2).trans ?_, (h 0).trans ?_, (h 1).trans ?_⟩
  · exact (congrArg ev (δ_two_triangle e)).trans (ev_curry_app _ _ _)
  · exact (congrArg ev (δ_triangle e 0)).trans (coneLeg_toConeOver _ i).symm
  · exact (congrArg ev (δ_triangle e 1)).trans (coneLeg_toConeOver _ i).symm

/-- Two triangles with the same sides are equal if simplices are determined by their edges. -/
theorem eq_of_forall_δ_eq {Q : SSet.{u}} (hQ : ESep Q) {x y : Q _⦋2⦌}
    (h : ∀ j, Q.δ (n := 1) j x = Q.δ (n := 1) j y) : x = y := by
  refine SSet.yonedaEquiv.symm.injective (hQ _ _ fun ψ => ?_)
  obtain ⟨j, φ, hφ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective (SSet.stdSimplex.objEquiv ψ)
    fun hs => absurd (Fintype.card_le_of_surjective _ hs) (by decide)
  change Q.map (SSet.stdSimplex.objEquiv ψ).op x = Q.map (SSet.stdSimplex.objEquiv ψ).op y
  rw [hφ, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg (Q.map φ.op) (h j)

/-- A right fibration has the lifting property for edges with a given end. -/
theorem exists_edge_lift {X Y : SSet.{u}} {q : X ⟶ Y} (hq : InfinityCat.IsRightFibration q)
    (x : X _⦋0⦌) (y : Y _⦋1⦌) (h : q.app _ x = Y.δ 0 y) :
    ∃ e : X _⦋1⦌, X.δ 0 e = x ∧ q.app _ e = y := by
  have := FurtherTheory.rightAnodyne_of_isCofinal (i := (SSet.stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]))
    ((InfinityCat.isCofinal_stdSimplex_map_iff _).2 rfl) q hq
  have sq : CommSq (SSet.yonedaEquiv.symm x) (SSet.stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) q
      (SSet.yonedaEquiv.symm y) := ⟨SSet.yonedaEquiv.injective (by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, h])⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_, ?_⟩
  · rw [← InfinityCat.yonedaEquiv_δ_comp, sq.fac_left, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- Every edge of a simplex with one vertex more lies in a triangle that ends at the last vertex. -/
theorem exists_eq_comp_tensorHomOf {n : ℕ} (ψ : ⦋1⦌ ⟶ ⦋n + 1⦌) :
    ∃ (φ : ⦋1⦌ ⟶ ⦋n⦌) (ψ' : ⦋1⦌ ⟶ ⦋2⦌),
      ψ = ψ' ≫ AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌) := by
  have hle : ψ.toOrderHom 0 ≤ ψ.toOrderHom 1 := ψ.toOrderHom.monotone (Fin.zero_le 1)
  have key (φ : ⦋1⦌ ⟶ ⦋n⦌) (ψ' : ⦋1⦌ ⟶ ⦋2⦌)
      (h₀ : ψ.toOrderHom 0 = (SimplexCategory.addTop.map φ).toOrderHom (ψ'.toOrderHom 0))
      (h₁ : ψ.toOrderHom 1 = (SimplexCategory.addTop.map φ).toOrderHom (ψ'.toOrderHom 1)) :
      ψ = ψ' ≫ AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌) := by
    rw [tensorHomOf_eq_addTop]
    ext i : 3
    fin_cases i
    exacts [h₀, h₁]
  generalize h₁ : ψ.toOrderHom 1 = b at hle
  generalize h₀ : ψ.toOrderHom 0 = a at hle
  induction b using Fin.lastCases with
  | last =>
    induction a using Fin.lastCases with
    | last =>
      exact ⟨SimplexCategory.const _ _ 0, SimplexCategory.const _ _ 2, key _ _
        (h₀.trans (SimplexCategory.addTop_map_apply_last _).symm)
        (h₁.trans (SimplexCategory.addTop_map_apply_last _).symm)⟩
    | cast a =>
      let φ : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ a
      exact ⟨φ, SimplexCategory.δ 1, key _ _
        (h₀.trans (SimplexCategory.addTop_map_apply_castSucc φ 0).symm)
        (h₁.trans (SimplexCategory.addTop_map_apply_last φ).symm)⟩
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last b))
    | cast a =>
      let φ := SimplexCategory.mkOfLe a b (Fin.castSucc_le_castSucc_iff.1 hle)
      exact ⟨φ, SimplexCategory.δ 2, key _ _
        (h₀.trans (SimplexCategory.addTop_map_apply_castSucc φ 0).symm)
        (h₁.trans (SimplexCategory.addTop_map_apply_castSucc φ 1).symm)⟩

/-- The slice over an object of a simplicial set whose simplices are determined by their edges has
the same property. -/
theorem esep_sliceOverVertex (hC : ESep C) (x : C _⦋0⦌) : ESep (SSet.sliceOverVertex x) := by
  refine esep_of_simplex fun n s t h => coneOver_injective _ _ ?_
  apply SSet.yonedaEquiv.symm.injective
  refine hC _ _ fun ψ => ?_
  obtain ⟨φ, ψ', hψ⟩ := exists_eq_comp_tensorHomOf (SSet.stdSimplex.objEquiv ψ)
  have key (r : (SSet.sliceOverVertex x) _⦋n⦌) : (SSet.yonedaEquiv.symm (coneOver r)).app _ ψ =
      C.map ψ'.op (coneOver ((SSet.sliceOverVertex x).map φ.op r)) := by
    change C.map (SSet.stdSimplex.objEquiv ψ).op (coneOver r) = _
    rw [hψ, op_comp, Functor.map_comp_apply]
    rfl
  rw [key, key, h]

section Nerve

variable {D : Type u} [SmallCategory D] {F : I ⟶ nerve D}

/-- An edge of the slice over a diagram in the nerve of a category is determined by its ends and its
image. -/
theorem edge_ext {w c : (sliceOverDiagram F) _⦋0⦌} (e e' : (sliceOverDiagram F).Edge w c)
    (h : (pullback.snd _ _ : sliceOverDiagram F ⟶ nerve D).app _ e.edge =
      (pullback.snd _ _ : sliceOverDiagram F ⟶ nerve D).app _ e'.edge) : e = e' := by
  refine SSet.Edge.ext (pullback_ext (coneOver_injective _ _
    (eq_of_forall_δ_eq (esep_ihom I (esep_nerve D)) fun j => ?_)) h)
  fin_cases j
  · exact (δ_triangle e.edge 0).trans
      ((congrArg edge (e.tgt_eq.trans e'.tgt_eq.symm)).trans (δ_triangle e'.edge 0).symm)
  · exact (δ_triangle e.edge 1).trans
      ((congrArg edge (e.src_eq.trans e'.src_eq.symm)).trans (δ_triangle e'.edge 1).symm)
  · exact (δ_two_triangle e.edge).trans ((congrArg _ h).trans (δ_two_triangle e'.edge).symm)

variable {J : Type u} [SmallCategory J] {P : J ⥤ D}

/-- The legs of a cone over a functor. -/
theorem coneLeg_eq_mk₁ (d : SSet.ConeOver (nerveMap P)) (j : J) :
    (InfinityCat.coneLeg d (nerveEquiv.symm j)).edge = ComposableArrows.mk₁ ((coneOf d).π.app j) :=
  ((InfinityCat.ConeLegSanity.legSimplex_eq _ _ _).trans rfl).trans
    (edge_eq_mk₁ (legEdgeAt d (nerveEquiv.symm j)))

/-- The source of an edge of the slice that ends at `c` has for legs the composites of the image of
the edge with the legs of `c`. -/
theorem coneLeg_source {e : (sliceOverDiagram (nerveMap P)) _⦋1⦌}
    {c : (sliceOverDiagram (nerveMap P)) _⦋0⦌} (hc : (sliceOverDiagram (nerveMap P)).δ 0 e = c)
    {a : D} (m : a ⟶ (coneOf (toConeOver c)).pt)
    (hm : (pullback.snd _ _ : sliceOverDiagram (nerveMap P) ⟶ nerve D).app _ e =
      ComposableArrows.mk₁ m) (j : J) :
    (InfinityCat.coneLeg (toConeOver ((sliceOverDiagram (nerveMap P)).δ 1 e))
      (nerveEquiv.symm j)).edge = ComposableArrows.mk₁ (m ≫ (coneOf (toConeOver c)).π.app j) := by
  subst hc
  obtain ⟨z, h₂, h₀, h₁⟩ := exists_triangle e (nerveEquiv.symm j)
  have hz : z = ComposableArrows.mk₂ m ((coneOf (toConeOver _)).π.app j) := nerve_eq_of_δ
    ((h₂.trans hm).trans (nerve.δ₂_mk₂_eq _ _).symm)
    ((h₀.trans (coneLeg_eq_mk₁ _ j)).trans (nerve.δ₀_mk₂_eq _ _).symm)
  exact h₁.symm.trans ((congrArg ((nerve D).δ 1) hz).trans (nerve.δ₁_mk₂_eq _ _))

/-- An arrow between the apexes of two cones that is compatible with their legs is the image of an
edge of the slice. -/
theorem exists_edge_of_hom (w c : (sliceOverDiagram (nerveMap P)) _⦋0⦌)
    (m : (coneOf (toConeOver w)).pt ⟶ (coneOf (toConeOver c)).pt)
    (hm : ∀ j, m ≫ (coneOf (toConeOver c)).π.app j = (coneOf (toConeOver w)).π.app j) :
    ∃ e : (sliceOverDiagram (nerveMap P)).Edge w c,
      (pullback.snd _ _ : sliceOverDiagram (nerveMap P) ⟶ nerve D).app _ e.edge =
        ComposableArrows.mk₁ m := by
  obtain ⟨e, he, hem⟩ := exists_edge_lift (isRightFibration_snd (nerveMap P)) c
    (ComposableArrows.mk₁ m) (((coneApex_toConeOver c).symm.trans (coneApex_eq _)).trans
      (nerve.edgeMk m).tgt_eq.symm)
  refine ⟨SSet.Edge.mk e ?_ he, hem⟩
  refine (bijective_toConeOver _).1 (vertex_ext ?_ fun v => ?_)
  · rw [coneApex_toConeOver, coneApex_eq]
    exact (SSet.δ_naturality_apply _ 1 e).trans
      ((congrArg ((nerve D).δ 1) hem).trans (nerve.edgeMk m).src_eq)
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective v
    have h (d : SSet.ConeOver (nerveMap P)) : (legEdgeAt d (nerveEquiv.symm j)).edge =
        (InfinityCat.coneLeg d (nerveEquiv.symm j)).edge :=
      (edge_eq_mk₁ (legEdgeAt d (nerveEquiv.symm j))).trans (coneLeg_eq_mk₁ d j).symm
    rw [h, h, coneLeg_source he m hem j, coneLeg_eq_mk₁, hm]

/-- The image of an edge of the slice is an arrow between the apexes of its ends that is compatible
with their legs. -/
theorem exists_hom_of_edge {w c : (sliceOverDiagram (nerveMap P)) _⦋0⦌}
    (e : (sliceOverDiagram (nerveMap P)).Edge w c) :
    ∃ m : (coneOf (toConeOver w)).pt ⟶ (coneOf (toConeOver c)).pt,
      (pullback.snd _ _ : sliceOverDiagram (nerveMap P) ⟶ nerve D).app _ e.edge =
        ComposableArrows.mk₁ m ∧
      ∀ j, m ≫ (coneOf (toConeOver c)).π.app j = (coneOf (toConeOver w)).π.app j := by
  have h (d : (sliceOverDiagram (nerveMap P)) _⦋0⦌) :
      (pullback.snd _ _ : sliceOverDiagram (nerveMap P) ⟶ nerve D).app _ d =
        nerveEquiv.symm (coneOf (toConeOver d)).pt :=
    (coneApex_toConeOver d).symm.trans (coneApex_eq _)
  obtain ⟨m, hm⟩ := InfinityCat.exists_eq_mk₁ _
    ((SSet.δ_naturality_apply _ 1 e.edge).symm.trans ((congrArg _ e.src_eq).trans (h w)))
    ((SSet.δ_naturality_apply _ 0 e.edge).symm.trans ((congrArg _ e.tgt_eq).trans (h c)))
  refine ⟨m, hm, fun j => InfinityCat.mk₁_injective ?_⟩
  rw [← coneLeg_source e.tgt_eq m hm j, e.src_eq, coneLeg_eq_mk₁]

/-- Limits in the ordinary sense are the final objects of the slice: for a functor `P` between
categories, an object of the slice over the diagram that `P` is of the nerves is final exactly when
its cone is a limit of `P`. -/
theorem isFinalObject_iff_isLimit (c : (sliceOverDiagram (nerveMap P)) _⦋0⦌) :
    IsFinalObject c ↔ Nonempty (IsLimit (coneOf (toConeOver c))) := by
  have := quasicategory_sliceOverDiagram (nerveMap P)
  rw [isFinalObject_iff_isHomTerminal]
  constructor
  · intro h
    refine ⟨IsLimit.ofExistsUnique fun s => ?_⟩
    obtain ⟨w, hw⟩ := (bijective_toConeOver _).2 (vertexOf s)
    have key : ∃! m : (coneOf (toConeOver w)).pt ⟶ (coneOf (toConeOver c)).pt,
        ∀ j, m ≫ (coneOf (toConeOver c)).π.app j = (coneOf (toConeOver w)).π.app j := by
      obtain ⟨v⟩ := SSet.nonempty_hom_of_trivialFibrations_toUnit (h w)
      obtain ⟨e⟩ := SSet.nonempty_edge_of_homSpace _ _ _ v
      obtain ⟨m, -, hm⟩ := exists_hom_of_edge e
      refine ⟨m, hm, fun m' hm' => ?_⟩
      obtain ⟨e₁, h₁⟩ := exists_edge_of_hom w c m hm
      obtain ⟨e₂, h₂⟩ := exists_edge_of_hom w c m' hm'
      have := SSet.map_edge_eq_of_trivialFibrations_toUnit_homSpace (h w) (pullback.snd _ _) e₂ e₁
      exact InfinityCat.mk₁_injective
        (h₂.symm.trans ((congrArg SSet.Edge.edge (nerve.homEquiv.injective this)).trans h₁))
    rw [hw] at key
    exact existsUnique_hom_of_arrow_eq (c := coneOf (vertexOf s))
      (((congrArg nerveEquiv (coneApex_vertexOf s)).trans (Equiv.apply_symm_apply _ _)).symm)
      (fun j => (congrArg (fun A : ComposableArrows D 1 => Arrow.mk (A.map' 0 1))
        ((edge_eq_mk₁ _).symm.trans (legEdgeAt_vertexOf s j))).symm) key
  · rintro ⟨h⟩
    refine isHomTerminal_of_esep (esep_pullback _ _ (esep_sliceOverVertex
      (esep_ihom _ (esep_nerve D)) _) (esep_nerve D)) c (fun w e e' => edge_ext e e' ?_) fun w => ?_
    · obtain ⟨m, hm, hm₁⟩ := exists_hom_of_edge e
      obtain ⟨m', hm', hm₁'⟩ := exists_hom_of_edge e'
      rw [hm, hm', h.hom_ext fun j => (hm₁ j).trans (hm₁' j).symm]
    · exact (exists_edge_of_hom w c (h.lift (coneOf (toConeOver w))) (h.fac _)).nonempty

/-- For a functor `P` between categories, an object of the slice over the nerve of `P` is final
exactly when its cone is a limit in the sense of the library. -/
theorem isFinalObject_iff_isLimitOfDiagram_nerveMap (c : (sliceOverDiagram (nerveMap P)) _⦋0⦌) :
    IsFinalObject c ↔ SSet.IsLimitOfDiagram (nerveMap P) (toConeOver c) :=
  (isFinalObject_iff_isLimit c).trans
    ⟨fun ⟨h⟩ => isLimitCone_of_isLimit _ h, isLimit_coneOf_of_isLimitCone _⟩

/-- A cone `s` of a functor `P`, with apex `s.pt` and legs `s.π.app j`, is an object of the slice
over the nerve of `P`.  The map to the cones of the library gives the cone with the same apex and
legs, and the object is final exactly when `s` is a limit of `P`. -/
theorem exists_coneLeg_eq (s : Cone P) : ∃ c : (sliceOverDiagram (nerveMap P)) _⦋0⦌,
    (pullback.snd _ _ : sliceOverDiagram (nerveMap P) ⟶ nerve D).app _ c = nerveEquiv.symm s.pt ∧
      (∀ j, ((ihom.ev (nerve J)).app (nerve D)).app (op ⦋1⦌) ((nerve J).σ 0 (nerveEquiv.symm j),
        coneOver ((pullback.fst _ _ : sliceOverDiagram (nerveMap P) ⟶ _).app _ c)) =
          ComposableArrows.mk₁ (s.π.app j)) ∧
      SSet.coneApex (toConeOver c) = nerveEquiv.symm s.pt ∧
      (∀ j, (InfinityCat.coneLeg (toConeOver c) (nerveEquiv.symm j)).edge =
        ComposableArrows.mk₁ (s.π.app j)) ∧
      (IsFinalObject c ↔ Nonempty (IsLimit s)) := by
  obtain ⟨c, hc⟩ := (bijective_toConeOver _).2 (vertexOf s)
  have hl (j : J) : (InfinityCat.coneLeg (toConeOver c) (nerveEquiv.symm j)).edge =
      ComposableArrows.mk₁ (s.π.app j) := by
    rw [hc]
    exact InfinityCat.ConeLegSanity.coneLeg_vertexOf s j
  have ha : SSet.coneApex (toConeOver c) = nerveEquiv.symm s.pt := by
    rw [hc, coneApex_vertexOf]
  refine ⟨c, (coneApex_toConeOver c).symm.trans ha, fun j => (coneLeg_toConeOver c _).symm.trans
    (hl j), ha, hl, (isFinalObject_iff_isLimitOfDiagram_nerveMap c).trans ?_⟩
  rw [hc]
  exact SSet.isLimitOfDiagram_vertexOf_iff s

/-- Two arrows `f : a ⟶ x` and `g : a ⟶ y` of a category are a cone over the diagram of the two
objects `x` and `y`, with legs `f` and `g`, and this cone is final exactly when `a` with `f` and `g`
is a product of `x` and `y`. -/
theorem exists_coneLeg_eq_pair {D : Type} [SmallCategory D] {a x y : D} (f : a ⟶ x) (g : a ⟶ y) :
    ∃ c : (sliceOverDiagram (nerveMap (pair x y))) _⦋0⦌,
      SSet.coneApex (toConeOver c) = nerveEquiv.symm a ∧
      (InfinityCat.coneLeg (toConeOver c) (nerveEquiv.symm ⟨WalkingPair.left⟩)).edge =
        ComposableArrows.mk₁ f ∧
      (InfinityCat.coneLeg (toConeOver c) (nerveEquiv.symm ⟨WalkingPair.right⟩)).edge =
        ComposableArrows.mk₁ g ∧
      (IsFinalObject c ↔ Nonempty (IsLimit (BinaryFan.mk f g))) :=
  let ⟨c, _, _, ha, hl, hc⟩ := exists_coneLeg_eq (BinaryFan.mk f g)
  ⟨c, ha, hl ⟨WalkingPair.left⟩, hl ⟨WalkingPair.right⟩, hc⟩

end Nerve

/-- For a diagram of any shape in a preorder, an object of the slice is final exactly when its cone
is a limit in the sense of the library. -/
theorem isFinalObject_iff_isLimitOfDiagram_preorder {P : Type u} [Preorder P] {F : I ⟶ nerve P}
    (c : (sliceOverDiagram F) _⦋0⦌) : IsFinalObject c ↔ SSet.IsLimitOfDiagram F (toConeOver c) := by
  rw [isFinalObject_iff_isGLB]
  refine Iff.trans ?_ (SSet.NerveLimit.isLimitCone_iff_isGLB F _).symm
  rw [coneApex_toConeOver]
  rfl

end ComparisonTheorems.LimitOfDiagram
