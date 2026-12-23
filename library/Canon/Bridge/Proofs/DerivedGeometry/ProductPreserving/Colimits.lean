import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.DerivedGeometry.AnimatedModule
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Limits.ProductClosure
import Canon.Lemmas.InfinityCat.LocalObjects.Colimits
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations

/-!
# Colimits of product-preserving functors to spaces

On the opposite of a small category with given product shapes and points, the functors to spaces
that take the shapes to products and the points to contractible spaces are closed under small
limits, and every functor receives an edge into one of a small set of them.  So they are reflective
among all functors and have small colimits (Lurie, *Higher topos theory*, Proposition 5.5.8.10),
and so do animated algebras and animated modules over any base.

## Main results

* `DerivedGeometry.ProductPreserving.exists_isStronglyInitial_underObjects`: the reflection.
* `DerivedGeometry.ProductPreserving.hasColimitsOfShape`: small colimits.
* `DerivedGeometry.animatedAlgebras.hasColimitsOfShape`,
  `DerivedGeometry.animatedModules.hasColimitsOfShape`: the instances.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat InfinityCat.DiscreteDiagram CoherentNerve.Subdiagram

noncomputable section

namespace DerivedGeometry

namespace ProductPreserving

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {C : Type} [Category.{u} C] {T Z : Type u} (P : T → ProductShape C) (pt : Z → C)

/-- The functors that take the given shapes to products and the given objects to points. -/
def functors : Set (((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :=
  {F | (∀ t, TakesToProduct (SSet.homOfVertex F) (P t).inl (P t).inr) ∧
    ∀ z, TakesToPoint (SSet.homOfVertex F) (pt z)}

/-- A limit taken value by value of such functors is one. -/
theorem mem_functors_of_isFinalCone {L : SSet.{u + 1}}
    {h : L ⊗ Δ[1] ⟶ (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}}
    {x : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (h₀ : ι₀ ≫ h = SSet.const x)
    (hx : ∀ i, IsFinalCone (h ≫ SSet.evalAt _ i) ((SSet.evalAt _ i).app _ x))
    (hl : ∀ l, (ι₁ ≫ h).app _ l ∈ functors P pt) : x ∈ functors P pt := by
  have hC : ∀ (S : Type (u + 1)) [Small.{u} S] (p : sset S ⟶ SSet.infinityCategoryOfSpaces.{u}),
      ∃ (c : sset S ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u})
        (y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌),
        ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y := fun S _ p =>
    exists_isFinalCone_kanComplexNerve (fun _ => inferInstanceAs (Small.{u} S)) p
  refine ⟨fun t => ?_, fun z => ?_⟩
  · exact (takesToProduct_iff_isHomotopyProduct _ _ _).2
      (isHomotopyProduct_map_of_isFinalCone (hC _) h₀ hx (pairEdge (P t).inl (P t).inr)
        fun l => (takesToProduct_iff_isHomotopyProduct _ _ _).1 ((hl l).1 t))
  · exact (takesToPoint_iff_isHomotopyProduct _ _).2
      ((isHomotopyProduct_map_of_isFinalCone (hC _) h₀ hx
        (e := fun s : PEmpty.{u + 2} => (PEmpty.elim s :
          SSet.Edge (opVertex (pt z)) (PEmpty.elim s)))
        fun l => ((takesToPoint_iff_isHomotopyProduct _ _).1 ((hl l).2 z)).congr rfl
          (fun s => s.elim) fun s => s.elim).congr rfl (fun s => s.elim) fun s => s.elim)

/-- The simplicial set of such functors. -/
abbrev part : SSet.{u + 1} :=
  (InfinityCat.fullSubcomplex ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u})
    (functors P pt) : SSet.{u + 1})

/-- The inclusion into all functors. -/
abbrev inclusion : part P pt ⟶ (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u} :=
  SSet.Subcomplex.ι _

/-- Small diagrams of such functors have final cones, which are final among all functors. -/
theorem exists_isFinalCone {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n))
    (q : L ⟶ part P pt) :
    ∃ (h : L ⊗ Δ[1] ⟶ part P pt) (x : (part P pt) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = SSet.const x ∧ IsFinalCone h x ∧
        IsFinalCone (h ≫ inclusion P pt) ((inclusion P pt).app _ x) := by
  obtain ⟨h, x, h₁, h₀, hh, hi⟩ : ∃ (h : L ⊗ Δ[1] ⟶
        (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u})
      (x : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌),
      ι₁ ≫ h = q ≫ inclusion P pt ∧ ι₀ ≫ h = SSet.const x ∧ IsFinalCone h x ∧
        ∀ i, IsFinalCone (h ≫ SSet.evalAt _ i) ((SSet.evalAt _ i).app _ x) :=
    exists_isFinalCone_functors_kanComplexNerve hL (q ≫ inclusion P pt)
  have hx : x ∈ functors P pt := mem_functors_of_isFinalCone P pt h₀ hi fun l => by
    rw [h₁]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (q.app _ l).2
  let x' : (part P pt) _⦋0⦌ := ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff x).2 hx⟩
  have hfull : IsFullInclusion (inclusion P pt) :=
    SSet.isFullInclusion_infinityCat_fullSubcomplex _
  obtain ⟨h', rfl⟩ := hfull.exists_lift h fun v => by
    obtain ⟨l, t⟩ := v
    obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    fin_cases j
    · refine ⟨x', (SSet.const_app_vertex x l).symm.trans ?_⟩
      exact (congrArg (fun φ : L ⟶ _ => φ.app _ l) h₀).symm.trans (congrArg (h.app _)
        (Prod.ext rfl (SSet.const_app_vertex (Z := L)
          (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) l)))
    · refine ⟨q.app _ l, ?_⟩
      exact (congrArg (fun φ : L ⟶ _ => φ.app _ l) h₁).symm.trans (congrArg (h.app _)
        (Prod.ext rfl (SSet.const_app_vertex (Z := L)
          (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) l)))
  have := hfull.mono
  refine ⟨h', x', ?_, ?_, IsFinalCone.of_isFullInclusion hfull (x := x') hh, hh⟩
  · rw [← cancel_mono (inclusion P pt)]
    exact (Category.assoc _ _ _).trans h₁
  · rw [← cancel_mono (inclusion P pt)]
    exact (Category.assoc _ _ _).trans (h₀.trans (const_comp x' (inclusion P pt)).symm)

/-- Such functors have small limits. -/
theorem hasSmallLimits : HasSmallLimits.{u} (part P pt) := by
  intro L hL p
  obtain ⟨h, x, h₁, h₀, hh, -⟩ := exists_isFinalCone P pt hL p
  obtain ⟨c, rfl, rfl⟩ := exists_coneCylinder_eq h x h₀ h₁
  exact ⟨c, (isLimitCone_iff_isFinalCone c).2 hh⟩

/-- The inclusion preserves small limits. -/
theorem preservesSmallLimits_inclusion :
    InfinityCat.PreservesSmallLimits.{u} (inclusion P pt) := by
  intro L hL p c hc
  refine ⟨(coneSpaceMap (inclusion P pt) p).app _ c, coneApex_coneSpaceMap _ p c,
    coneLegs_coneSpaceMap _ p c, (isLimitCone_iff_isFinalCone _).2 ?_⟩
  rw [coneCylinder_coneSpaceMap, coneApex_coneSpaceMap]
  obtain ⟨h, x, h₁, h₀, hh, hi⟩ := exists_isFinalCone P pt hL p
  exact IsFinalCone.comp_of_comp (inclusion P pt) ((ι₁_coneCylinder c).trans h₁.symm)
    (ι₀_coneCylinder c) h₀ ((isLimitCone_iff_isFinalCone c).1 hc) hh hi

/-- A map from a standard point has the value at the point. -/
theorem lift_const_uncurry {X : SSet.{u + 1}} (F : ((ihom (opIndex C)).obj X) _⦋0⦌) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      uncurry (SSet.yonedaEquiv.symm F) = SSet.homOfVertex F := by
  rw [SSet.homOfVertex]
  congr 1

/-- **Every functor has a universal edge into those that preserve the given products.** -/
theorem exists_isStronglyInitial_underObjects
    (c : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :
    ∃ v : (underObjects (inclusion P pt) c) _⦋0⦌, IsStronglyInitial v := by
  have hS : HasSmallFillers.{u} SSet.infinityCategoryOfSpaces.{u} :=
    hasSmallFillers_of_hasSmallSimplices (hasSmallSimplices_simplicialNerve _)
  have hC := hS.functors (small_opIndex C)
  have hD : HasSmallFillers.{u} (part P pt) := hC.fullSubcomplex _
  let I := opIndex C
  obtain ⟨V, hV, hbound⟩ := exists_bounded_transformations (𝟙 I) P pt (small_opIndex C)
    (SSet.homOfVertex c)
  let M : Set ((part P pt) _⦋0⦌) := {t | ∀ a, objAt (SSet.homOfVertex t.1) a ∈ V}
  have : Small.{u} M := by
    have := small_diagrams (small_opIndex C) V
    refine small_of_injective (β := {p : I ⟶ SimplicialNerve InfinityCat.Kan.{u} //
      ∀ a, objAt p a ∈ V}) (f := fun t => ⟨SSet.homOfVertex t.1.1, t.2⟩) fun t t' h => ?_
    refine Subtype.ext (Subtype.ext ?_)
    rw [← SSet.diagramVertex_homOfVertex_eq t.1.1, ← SSet.diagramVertex_homOfVertex_eq t'.1.1]
    exact congrArg SSet.diagramVertex (congrArg Subtype.val h)
  obtain ⟨S, hSmall, hrep⟩ := exists_small_underObjects_representatives hC (inclusion P pt) c M
  have := underObjects.quasicategory (inclusion P pt) c
  refine exists_isStronglyInitial_of_weaklyInitial hC hD (hasSmallLimits P pt)
    (preservesSmallLimits_inclusion P pt) S fun x => ?_
  let fx : Δ[0] ⟶ underObjects (inclusion P pt) c := SSet.yonedaEquiv.symm x
  let d : (part P pt) _⦋0⦌ := (underObjects.base _ _).app _ x
  have hfd : fx ≫ underObjects.base _ _ = SSet.yonedaEquiv.symm d := by
    rw [SSet.yonedaEquiv.eq_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let o : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let H : I ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u} :=
    I ◁ lift (SSet.const o) (𝟙 Δ[1]) ≫ uncurry (underObjects.homotopy fx)
  have hH : ∀ i : Fin 2, lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H =
      lift (𝟙 I) (SSet.const o) ≫ uncurry
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ underObjects.homotopy fx) := by
    intro i
    rw [uncurry_natural_left]
    simp only [H, ← Category.assoc]
    congr 1
  have H₀ : ι₀ ≫ H = SSet.homOfVertex c := by
    refine (hH 0).trans ?_
    rw [show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      underObjects.homotopy fx = SSet.const c from (underObjects.homotopy_ends fx).1,
      ← SSet.yonedaEquiv_symm_zero, lift_const_uncurry]
  let p := SSet.homOfVertex d.1
  have H₁ : ι₁ ≫ H = 𝟙 I ≫ p := by
    refine (hH 1).trans ?_
    rw [show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      underObjects.homotopy fx = (fx ≫ underObjects.base _ _) ≫ inclusion P pt from
        (underObjects.homotopy_ends fx).2, hfd, Category.id_comp,
      show SSet.yonedaEquiv.symm d ≫ inclusion P pt = SSet.yonedaEquiv.symm d.1 from
        SSet.yonedaEquiv_symm_comp _ _, lift_const_uncurry]
  have hd := (InfinityCat.vertex_mem_fullSubcomplex_iff d.1).1 d.2
  obtain ⟨p', H', Q, R, hV', hP', hpt', -, -, Q₀, Q₁, -, R₁, R₀', R₁'⟩ :=
    hbound p H H₀ H₁ hd.1 hd.2
  let t : (part P pt) _⦋0⦌ :=
    ⟨SSet.diagramVertex (X := SSet.infinityCategoryOfSpaces.{u}) p',
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 (by
        refine (congrArg (fun q => (∀ t, TakesToProduct q (P t).inl (P t).inr) ∧
          ∀ z, TakesToPoint q (pt z)) (SSet.homOfVertex_diagramVertex_eq
            (X := SSet.infinityCategoryOfSpaces.{u}) p')).mpr ⟨hP', hpt'⟩)⟩
  have ht : t ∈ M := fun a => (congrArg (fun q => objAt q a ∈ V)
    (SSet.homOfVertex_diagramVertex_eq (X := SSet.infinityCategoryOfSpaces.{u}) p')).mpr (hV' a)
  have hQ : ∀ (i : Fin 2) (q : I ⟶ SSet.infinityCategoryOfSpaces.{u}),
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Q = q →
        (curry Q).app _ (stdSimplex.obj₀Equiv.symm i) = SSet.diagramVertex q := by
    intro i q hq
    refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_zero _).trans
      (Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm))
    refine (SSet.const_comp _ _).symm.trans ((curry_natural_left _ _).symm.trans ?_)
    rw [← hq]
    refine congrArg curry ?_
    ext n ⟨b, z⟩
    rfl
  have hpd : SSet.diagramVertex p = d.1 := SSet.diagramVertex_homOfVertex_eq d.1
  obtain ⟨a, ha⟩ : ∃ a : Δ[1] ⟶ part P pt, a ≫ inclusion P pt = curry Q := by
    refine (SSet.isFullInclusion_infinityCat_fullSubcomplex _ :
      IsFullInclusion (inclusion P pt)).exists_lift (curry Q) fun v => ?_
    obtain ⟨i, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective v
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    exacts [⟨t, (hQ 0 p' Q₀).symm⟩, ⟨d, hpd.symm.trans (hQ 1 p Q₁).symm⟩]
  have ha' : ∀ (i : Fin 2) (z : (part P pt) _⦋0⦌),
      (curry Q).app _ (stdSimplex.obj₀Equiv.symm i) = z.1 →
      a.app _ (stdSimplex.obj₀Equiv.symm i) = z := fun i z hz =>
    Subtype.ext ((congrArg (fun φ : Δ[1] ⟶ _ => φ.app _ (stdSimplex.obj₀Equiv.symm i)) ha).trans hz)
  let ρ : I ⊗ (Δ[1] ⊗ Δ[1]) ⟶ (I ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)
  let G : Δ[1] ⊗ Δ[1] ⟶ (ihom I).obj SSet.infinityCategoryOfSpaces.{u} := curry (ρ ≫ R)
  have G₀ : ι₀ ≫ G = SSet.const c := by
    refine uncurry_injective ?_
    rw [uncurry_natural_left,
      show SSet.const c = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm c by
        rw [SSet.yonedaEquiv_symm_zero, comp_const], uncurry_natural_left]
    refine ((congrArg (_ ≫ ·) (uncurry_curry _)).trans (Eq.trans ?_ R₀')).trans ?_
    · ext n ⟨j, s⟩
      rfl
    · refine (congrArg (fst _ _ ≫ ·) (lift_const_uncurry c).symm).trans ?_
      ext n ⟨j, s⟩
      exact congrArg (fun z => (uncurry (SSet.yonedaEquiv.symm c)).app n (j, z))
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
  have G₁ : ι₁ ≫ G = a ≫ inclusion P pt := by
    refine uncurry_injective ?_
    rw [uncurry_natural_left, ha]
    refine ((congrArg (_ ≫ ·) (uncurry_curry _)).trans (Eq.trans ?_ R₁')).trans
      ((congrArg (· ≫ Q) (id_whiskerRight _ _)).trans
        ((Category.id_comp Q).trans (uncurry_curry Q).symm))
    ext n ⟨j, s⟩
    rfl
  let f : Δ[1] ⟶ underObjects (inclusion P pt) c := underObjects.mk a G G₀ G₁
  have hf : SSet.stdSimplex.δ 0 ≫ f = fx := by
    rw [stdSimplex.δ_zero_eq_const]
    refine underObjects.hom_ext ?_ (uncurry_injective ?_)
    · rw [Category.assoc, underObjects.mk_base, hfd, const_comp, ha' 1 d ((hQ 1 p Q₁).trans hpd),
        SSet.yonedaEquiv_symm_zero]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, uncurry_natural_left]
      have e : uncurry (underObjects.homotopy fx) = I ◁ snd _ _ ≫ H := by
        simp only [H, ← Category.assoc]
        conv_lhs => rw [← Category.id_comp (uncurry _)]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) <;> ext n ⟨j, z, s⟩ <;> rfl
      rw [e, ← R₁]
      refine (congrArg (_ ≫ ·) (uncurry_curry _)).trans ?_
      ext n ⟨j, z, s⟩
      rfl
  let y : (underObjects (inclusion P pt) c) _⦋0⦌ :=
    SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ f)
  obtain ⟨t', e, he⟩ := underObjects.exists_ofEdge_eq y
  have hy : t' ∈ M := by
    have h₁ : (underObjects.base _ _).app _ y = t := by
      change (underObjects.base _ _).app _ (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ f)) = t
      rw [← SSet.yonedaEquiv_comp, Category.assoc, underObjects.mk_base,
        stdSimplex.δ_one_eq_const, const_comp, SSet.yonedaEquiv_const]
      exact ha' 0 t (hQ 0 p' Q₀)
    have h₂ : (underObjects.base _ _).app _ (underObjects.ofEdge e) = t' := by
      rw [underObjects.ofEdge, ← SSet.yonedaEquiv_comp, underObjects.mk_base]
      exact SSet.yonedaEquiv_const _
    rw [← h₂, he, h₁]
    exact ht
  obtain ⟨s, hs, ⟨b⟩⟩ := hrep t' hy e
  have b' : Edge s y := he ▸ b
  let m : Edge y x := Edge.mk (SSet.yonedaEquiv f)
    ((δ_yonedaEquiv_eq_app f 1).trans (by
      change _ = SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ f)
      rw [stdSimplex.δ_one_eq_const, const_comp, SSet.yonedaEquiv_const]
      rfl))
    ((δ_yonedaEquiv_eq_app f 0).trans (by
      have := congrArg SSet.yonedaEquiv hf
      rw [stdSimplex.δ_zero_eq_const, const_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at this
      exact this))
  exact ⟨s, hs, nonempty_edge_trans b' m⟩

/-- **Such functors have small colimits.** -/
theorem hasColimitsOfShape {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K (part P pt) := by
  let X : SSet.QCat.{u + 1} :=
    ⟨(ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}, inferInstance⟩
  let D : SSet.QCat.{u + 1} := ⟨part P pt, quasicategory_fullSubcomplex _⟩
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_of_underObjects (C := X) (D := D)
    (ObjectProperty.homMk (inclusion P pt)) fun c => exists_isStronglyInitial_underObjects P pt c
  exact hasColimitsOfShape_of_isLeftAdjoint_ι (L := L.hom) hL
    (hasColimitsOfShape_functors (hasColimitsOfShape_kanComplexNerve hK))

end ProductPreserving

variable (k : Type u) [CommRing k]

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- **Animated algebras have small colimits.** -/
theorem animatedAlgebras.hasColimitsOfShape {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K (animatedAlgebras k) := by
  let P : ULift.{u} (PolynomialAlgebraCat k × PolynomialAlgebraCat k) →
      ProductShape (PolynomialAlgebraCat k) := fun t =>
    ⟨_, _, _, t.down.1.inl t.down.2, t.down.1.inr t.down.2⟩
  let pt : PUnit.{u + 1} → PolynomialAlgebraCat k := fun _ => ⟨0⟩
  have h : {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} =
      ProductPreserving.functors P pt :=
    Set.ext fun F => ⟨fun hF => ⟨fun t => hF.2 _ _, fun _ => hF.1⟩,
      fun hF => ⟨hF.2 PUnit.unit, fun R S => hF.1 ⟨(R, S)⟩⟩⟩
  change HasColimitsOfShape K (InfinityCat.fullSubcomplex _
    {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} : SSet.{u + 1})
  rw [h]
  exact ProductPreserving.hasColimitsOfShape P pt hK

/-- **Animated modules have small colimits.** -/
theorem animatedModules.hasColimitsOfShape {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K (animatedModules k) := by
  let P : ULift.{u} (PolynomialModuleCat k × PolynomialModuleCat k) →
      ProductShape (PolynomialModuleCat k) := fun t =>
    ⟨_, _, _, PolynomialModuleCat.inl t.down.1 t.down.2, PolynomialModuleCat.inr t.down.1 t.down.2⟩
  let pt : PUnit.{u + 1} → PolynomialModuleCat k := fun _ => ⟨⟨0⟩, 0⟩
  have h : {F | IsProductPreservingModule k (SSet.homOfVertex F)} =
      ProductPreserving.functors P pt :=
    Set.ext fun F => ⟨fun hF => ⟨fun t => hF.2 _ _, fun _ => hF.1⟩,
      fun hF => ⟨hF.2 PUnit.unit, fun R S => hF.1 ⟨(R, S)⟩⟩⟩
  change HasColimitsOfShape K (InfinityCat.fullSubcomplex _
    {F | IsProductPreservingModule k (SSet.homOfVertex F)} : SSet.{u + 1})
  rw [h]
  exact ProductPreserving.hasColimitsOfShape P pt hK

end DerivedGeometry

end
