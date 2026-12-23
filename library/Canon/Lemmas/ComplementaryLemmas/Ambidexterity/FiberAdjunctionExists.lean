import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.AdjunctionOfFactor
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FiberTwoCells
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FullInclusions

/-!
# Existence of the pushforward–pullback adjunctions

Let `q : C ⟶ X` be an inner fibration with Cartesian and coCartesian lifts of edges, over any
simplicial set `X`, and `f : x ⟶ y` an edge of `X`.  A coCartesian transport along `f` from the
fibre over `x` and a Cartesian transport along `f` to the fibre over `y` make their functors
adjoint, with the unit that joins the two transports.

## Main results

* `ComplementaryLemmas.unit_transport_iff`: the condition on the unit of an `SSet.FiberAdjunction`, in
  terms of 2-cells of the homotopy 2-category.
* `ComplementaryLemmas.exists_adjunction_of_transports`: the adjunction of two transports.
* `ComplementaryLemmas.nonempty_fiberAdjunction`: an `SSet.FiberAdjunction` exists for every edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComplementaryLemmas

open InfinityCat InfinityCat.TwoCells CartesianCells

variable {C X : SSet.{u}}

attribute [local instance] homCategoryQCat

/-- The part of an inner fibration over an edge of the base is a quasicategory. -/
theorem quasicategory_overEdge (q : C ⟶ X) [InnerFibration q] {x y : X _⦋0⦌} (f : SSet.Edge x y) :
    Quasicategory (overEdge q f) := by
  have h₁ : innerFibrations (pullback.snd q (SSet.yonedaEquiv.symm f.edge)) :=
    MorphismProperty.pullback_snd _ _ (mem_innerFibrations q)
  have h₂ : innerFibrations (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
    ((quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1
      (ChainColimit.quasicategory_stdSimplex 1)).mem
  exact (quasicategory_iff_of_isTerminal (pullback.snd q (SSet.yonedaEquiv.symm f.edge) ≫
    stdSimplex.isTerminalObj₀.from _) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.comp_mem _ _ h₁ h₂⟩

variable (q : C ⟶ X) [InnerFibration q] {x y : X _⦋0⦌} (f : SSet.Edge x y)

/-- The part of an inner fibration over an edge of the base. -/
noncomputable abbrev overEdgeQCat : SSet.QCat.{u} := ⟨overEdge q f, quasicategory_overEdge q f⟩

/-- The inclusion of the fibre over the start of an edge. -/
noncomputable abbrev srcIncl : fiberQCat q x ⟶ overEdgeQCat q f :=
  ObjectProperty.homMk (overEdgeSrc q f)

/-- The inclusion of the fibre over the end of an edge. -/
noncomputable abbrev tgtIncl : fiberQCat q y ⟶ overEdgeQCat q f :=
  ObjectProperty.homMk (overEdgeTgt q f)

/-- The class of a homotopy is its 2-cell. -/
theorem isHomotopyClass_base {D E : SSet.QCat.{u}} {f g : D ⟶ E} (h : D.obj ⊗ Δ[1] ⟶ E.obj)
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) :
    IsHomotopyClass h (CatEnrichedOrdinary.Hom.base (twoCell h h₀ h₁)) :=
  (isHomotopyClass_iff _ h).2 ⟨h₀, h₁, rfl⟩

/-- Postcomposition acts on classes of homotopies. -/
theorem isHomotopyClass_hoPost {K D D' : SSet.{u}} {H : K ⊗ Δ[1] ⟶ D}
    {a b : hoFunctor.obj ((ihom K).obj D)} {Q : a ⟶ b} (g : D ⟶ D')
    (hQ : IsHomotopyClass H Q) : IsHomotopyClass (H ≫ g) ((hoPost K g).map Q) := by
  obtain ⟨e, he, rfl⟩ := hQ
  refine ⟨_, ?_, rfl⟩
  change ((ihom K).map g).app _ e.edge = _
  rw [he, ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right]

/-- Whiskering a 2-cell on the right is postcomposition. -/
theorem base_whiskerRight {A B E : SSet.QCat.{u}} {f g : A ⟶ B} (m : f ⟶ g) (s : B ⟶ E) :
    CatEnrichedOrdinary.Hom.base (Bicategory.whiskerRight m s) =
      (hoPost A.obj s.hom).map (CatEnrichedOrdinary.Hom.base m) := by
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  rw [twoCell_whiskerRight h h₀ h₁ s (by rw [← Category.assoc, h₀]; rfl)
    (by rw [← Category.assoc, h₁]; rfl)]
  exact (isHomotopyClass_base _ _ _).eq (isHomotopyClass_hoPost _ (isHomotopyClass_base _ _ _))

/-- Whiskering a 2-cell on the left is precomposition. -/
theorem base_whiskerLeft {A B E : SSet.QCat.{u}} {f g : B ⟶ E} (s : A ⟶ B) (m : f ⟶ g) :
    CatEnrichedOrdinary.Hom.base (Bicategory.whiskerLeft s m) =
      (hoPre s.hom E.obj).map (CatEnrichedOrdinary.Hom.base m) := by
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  rw [whiskerLeft_twoCell h h₀ h₁ s (by rw [← Category.assoc, ι₀_comp, Category.assoc, h₀]; rfl)
    (by rw [← Category.assoc, ι₁_comp, Category.assoc, h₁]; rfl)]
  exact (isHomotopyClass_base _ _ _).eq ((isHomotopyClass_base _ _ _).hoPre s.hom)

variable {q f} in
/-- The transport form of the unit of an adjunction, in terms of 2-cells. -/
theorem unit_transport_iff {F : fiberQCat q x ⟶ fiberQCat q y} {G : fiberQCat q y ⟶ fiberQCat q x}
    (η : 𝟙 (fiberQCat q x) ⟶ F ≫ G) {a : fiber q x ⊗ Δ[1] ⟶ overEdge q f}
    {b : fiber q y ⊗ Δ[1] ⟶ overEdge q f} (a₀ : ι₀ ≫ a = (srcIncl q f).hom)
    (a₁ : ι₁ ≫ a = (F ≫ tgtIncl q f).hom) (b₀ : ι₀ ≫ b = (G ≫ srcIncl q f).hom)
    (b₁ : ι₁ ≫ b = (tgtIncl q f).hom) :
    (∃ (P : (hoPost (fiber q x) (overEdgeSrc q f)).obj
        (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q x))) ⟶
        (hoPost (fiber q x) (overEdgeTgt q f)).obj (CatEnrichedOrdinary.homEquiv F))
      (Q : (hoPost (fiber q y) (overEdgeSrc q f)).obj (CatEnrichedOrdinary.homEquiv G) ⟶
        (hoPost (fiber q y) (overEdgeTgt q f)).obj
          (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q y)))),
      IsHomotopyClass a P ∧ IsHomotopyClass b Q ∧
      P = (hoPost (fiber q x) (overEdgeSrc q f)).map η.base ≫
        (hoPre F.hom (overEdge q f)).map Q) ↔
    Bicategory.whiskerRight η (srcIncl q f) ≫ (Bicategory.associator F G (srcIncl q f)).hom ≫
        Bicategory.whiskerLeft F (twoCell (f := G ≫ srcIncl q f) (g := tgtIncl q f) b b₀ b₁) =
      (Bicategory.leftUnitor (srcIncl q f)).hom ≫
        twoCell (f := srcIncl q f) (g := F ≫ tgtIncl q f) a a₀ a₁ := by
  have ha := isHomotopyClass_base (f := srcIncl q f) (g := F ≫ tgtIncl q f) a a₀ a₁
  have hb := isHomotopyClass_base (f := G ≫ srcIncl q f) (g := tgtIncl q f) b b₀ b₁
  generalize twoCell (f := srcIncl q f) (g := F ≫ tgtIncl q f) a a₀ a₁ = α at ha ⊢
  generalize twoCell (f := G ≫ srcIncl q f) (g := tgtIncl q f) b b₀ b₁ = β at hb ⊢
  have hl : CatEnrichedOrdinary.Hom.base (Bicategory.whiskerRight η (srcIncl q f) ≫
      (Bicategory.associator F G (srcIncl q f)).hom ≫ Bicategory.whiskerLeft F β) =
      (hoPost (fiber q x) (overEdgeSrc q f)).map η.base ≫ (hoPre F.hom (overEdge q f)).map
        (CatEnrichedOrdinary.Hom.base β) :=
    congrArg₂ (· ≫ ·) (base_whiskerRight η (srcIncl q f))
      ((congrArg₂ (· ≫ ·) (CatEnrichedOrdinary.Hom.base_eqToHom (Category.assoc F G (srcIncl q f)))
        (base_whiskerLeft F β)).trans (Category.id_comp _))
  have hr : CatEnrichedOrdinary.Hom.base ((Bicategory.leftUnitor (srcIncl q f)).hom ≫ α) =
      CatEnrichedOrdinary.Hom.base α :=
    (congrArg (· ≫ _) (CatEnrichedOrdinary.Hom.base_eqToHom (Category.id_comp (srcIncl q f)))).trans
      (Category.id_comp _)
  constructor
  · rintro ⟨P, Q, hP, hQ, e⟩
    have eP : P = CatEnrichedOrdinary.Hom.base α := hP.eq ha
    have eQ : Q = CatEnrichedOrdinary.Hom.base β := hQ.eq hb
    rw [eP, eQ] at e
    exact CatEnrichedOrdinary.Hom.ext _ _ (hl.trans (e.symm.trans hr.symm))
  · intro e
    exact ⟨CatEnrichedOrdinary.Hom.base α, CatEnrichedOrdinary.Hom.base β, ha, hb,
      hr.symm.trans ((congrArg CatEnrichedOrdinary.Hom.base e).symm.trans hl)⟩

variable {q}

omit [InnerFibration q] in
/-- A map over a vertex is a map to the fibre. -/
theorem exists_lift_fiber {z : X _⦋0⦌} {K : SSet.{u}} (g : K ⟶ C) (hg : g ≫ q = SSet.const z) :
    ∃ g' : K ⟶ fiber q z, g' ≫ pullback.fst _ _ = g :=
  ⟨pullback.lift g (stdSimplex.isTerminalObj₀.from K) (by rw [hg, comp_const]),
    pullback.lift_fst _ _ _⟩

/-- The ends of a homotopy over an edge lie over the ends of the edge. -/
theorem ι₀_snd_edge {K : SSet.{u}} :
    (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ snd K Δ[1] ≫ SSet.yonedaEquiv.symm f.edge = SSet.const x := by
  rw [← Category.assoc, ι₀_snd, const_comp]
  congr 1
  change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op f.edge = x
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide]
  exact f.src_eq

/-- The ends of a homotopy over an edge lie over the ends of the edge. -/
theorem ι₁_snd_edge {K : SSet.{u}} :
    (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ snd K Δ[1] ≫ SSet.yonedaEquiv.symm f.edge = SSet.const y := by
  rw [← Category.assoc, ι₁_snd, const_comp]
  congr 1
  change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op f.edge = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide]
  exact f.tgt_eq

/-- CoCartesian lifts of edges give a functor between the fibres and a coCartesian transport to
it. -/
theorem exists_pushHomotopy (hq : ∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 1 s = q.app _ c →
    ∃ e : C _⦋1⦌, C.δ 1 e = c ∧ q.app _ e = s ∧ IsCocartesianEdge q e) :
    ∃ (F : fiberQCat q x ⟶ fiberQCat q y) (h : fiber q x ⊗ Δ[1] ⟶ C),
      h ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧ ι₀ ≫ h = pullback.fst _ _ ∧
      ι₁ ≫ h = F.hom ≫ pullback.fst _ _ ∧
      ∀ c, IsCocartesianEdge q (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ h)) := by
  have hco : IsCoCartesianFibration q := ⟨inferInstance, fun c s hs => by
    obtain ⟨e, he, hes, hec⟩ := hq c s hs
    refine ⟨e, he, hes, fun n σ₀ τ hτ hσ₀ => ?_⟩
    obtain ⟨⟨l⟩⟩ := hec n σ₀ τ hσ₀ ⟨hτ⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩⟩
  obtain ⟨h, hh, h₀, he⟩ := hco.exists_coCartesian_homotopy (pullback.fst _ _ : fiber q x ⟶ C)
    (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge) (by
      rw [ι₀_snd_edge, pullback.condition]; rfl)
  obtain ⟨F, hF⟩ := exists_lift_fiber (q := q) (z := y) (ι₁ ≫ h)
    (by rw [Category.assoc, hh, ι₁_snd_edge])
  exact ⟨ObjectProperty.homMk F, h, hh, h₀, hF.symm, fun c n σ τ hσ sq => by
    obtain ⟨l, h₁, h₂⟩ := he c n σ τ sq.w hσ
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩⟩

/-- Cartesian lifts of edges give a functor between the fibres and a Cartesian transport to it. -/
theorem exists_pullHomotopy (hq : ∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 0 s = q.app _ c →
    ∃ e : C _⦋1⦌, C.δ 0 e = c ∧ q.app _ e = s ∧ SSet.IsCartesianEdge q e) :
    ∃ (G : fiberQCat q y ⟶ fiberQCat q x) (h : fiber q y ⊗ Δ[1] ⟶ C),
      h ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧ ι₀ ≫ h = G.hom ≫ pullback.fst _ _ ∧
      ι₁ ≫ h = pullback.fst _ _ ∧
      ∀ c, SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ h)) := by
  have hco : IsCoCartesianFibration (opFunctor.map q) := ⟨SSet.JoyalHorn.innerFibration_op,
    fun c s hs => by
    obtain ⟨e, he, hes, hec⟩ := hq (opObjEquiv c) (opObjEquiv s)
      ((congrArg opObjEquiv (op_δ X 1 s)).symm.trans (congrArg opObjEquiv hs))
    exact ⟨opObjEquiv.symm e, (op_δ C 1 _).trans (congrArg opObjEquiv.symm he),
      congrArg opObjEquiv.symm hes, (isCartesianEdge_iff_isCoCartesianEdge_op e).1 hec⟩⟩
  obtain ⟨h, hh, h₀, he⟩ := exists_cartesian_transport hco (pullback.fst _ _ : fiber q y ⟶ C)
    (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge) (by
      rw [ι₁_snd_edge, pullback.condition]; rfl)
  obtain ⟨G, hG⟩ := exists_lift_fiber (q := q) (z := x) (ι₀ ≫ h)
    (by rw [Category.assoc, hh, ι₀_snd_edge])
  exact ⟨ObjectProperty.homMk G, h, hh, hG.symm, h₀, fun c =>
    (isCartesianEdge_iff_isCoCartesianEdge_op _).2 (he c)⟩

/-- Bijectivity of a composite with an isomorphism in the middle. -/
theorem bijective_comp_iso_comp {V P : Type*} [Category V] {a b c d : V} {φ : P → (a ⟶ b)}
    (hφ : Function.Bijective φ) (i : b ≅ c) {k : c ⟶ d}
    (hk : Function.Bijective fun n : a ⟶ c => n ≫ k) :
    Function.Bijective fun m => φ m ≫ i.hom ≫ k := by
  have h := (hk.comp i.homToEquiv.bijective).comp hφ
  simpa [Function.comp_def] using h

/-- Bijectivity of a composite with an isomorphism in the middle. -/
theorem bijective_comp_iso_comp' {V P : Type*} [Category V] {a b c d : V} {φ : P → (c ⟶ d)}
    (hφ : Function.Bijective φ) (i : c ≅ b) {k : a ⟶ b}
    (hk : Function.Bijective fun n : b ⟶ d => k ≫ n) :
    Function.Bijective fun m => k ≫ i.inv ≫ φ m := by
  have h := (hk.comp i.homFromEquiv.bijective).comp hφ
  simpa [Function.comp_def] using h

/-- A coCartesian and a Cartesian transport along one edge make their functors adjoint, with the
unit that joins the transports. -/
theorem exists_adjunction_of_transports {F : fiberQCat q x ⟶ fiberQCat q y}
    {G : fiberQCat q y ⟶ fiberQCat q x} {a : fiber q x ⊗ Δ[1] ⟶ overEdge q f}
    {b : fiber q y ⊗ Δ[1] ⟶ overEdge q f} (a₀ : ι₀ ≫ a = (srcIncl q f).hom)
    (a₁ : ι₁ ≫ a = (F ≫ tgtIncl q f).hom) (b₀ : ι₀ ≫ b = (G ≫ srcIncl q f).hom)
    (b₁ : ι₁ ≫ b = (tgtIncl q f).hom)
    (ha : ∀ c, IsCoCartesianEdge (pullback.snd q (SSet.yonedaEquiv.symm f.edge))
      (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ a)))
    (hb : ∀ c, SSet.IsCartesianEdge (pullback.snd q (SSet.yonedaEquiv.symm f.edge))
      (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ b))) :
    ∃ A : Bicategory.Adjunction F G,
      Bicategory.whiskerRight A.unit (srcIncl q f) ≫
          (Bicategory.associator F G (srcIncl q f)).hom ≫
          Bicategory.whiskerLeft F (twoCell (f := G ≫ srcIncl q f) (g := tgtIncl q f) b b₀ b₁) =
        (Bicategory.leftUnitor (srcIncl q f)).hom ≫
          twoCell (f := srcIncl q f) (g := F ≫ tgtIncl q f) a a₀ a₁ := by
  have := ChainColimit.quasicategory_stdSimplex.{u} 1
  have hp : InnerFibration (pullback.snd q (SSet.yonedaEquiv.symm f.edge)) :=
    ⟨MorphismProperty.pullback_snd (P := innerFibrations) _ _ (mem_innerFibrations q)⟩
  refine exists_adjunction_of_factor (S := srcIncl q f) (T := tgtIncl q f)
    (twoCell (f := srcIncl q f) (g := F ≫ tgtIncl q f) a a₀ a₁)
    (twoCell (f := G ≫ srcIncl q f) (g := tgtIncl q f) b b₀ b₁)
    (fun {D} s t => ?_) fun {D} s t => ?_
  · have hw := whiskerLeft_twoCell (f := G ≫ srcIncl q f) (g := tgtIncl q f) b b₀ b₁ t
      (by rw [← Category.assoc, ι₀_comp, Category.assoc, b₀]; rfl)
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, b₁]; rfl)
    have hbt (k : D.obj _⦋0⦌) : SSet.IsCartesianEdge (pullback.snd q (SSet.yonedaEquiv.symm f.edge))
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ t.hom ▷ Δ[1] ≫ b)) := by
      rw [component_whiskerRight]
      exact hb _
    refine bijective_comp_iso_comp
      ((isFullInclusion_overEdgeSrc q f).bijective_whiskerRight (J := srcIncl q f) s (t ≫ G))
      (Bicategory.associator t G (srcIncl q f)) ?_
    rw [hw]
    refine bijective_comp_of_cartesian (isThin_stdSimplex 1) hp _ _ _ hbt (Below.of_eq ?_)
    change (s.hom ≫ overEdgeSrc q f) ≫ pullback.snd _ _ =
      (t.hom ≫ G.hom ≫ overEdgeSrc q f) ≫ pullback.snd _ _
    simp only [Category.assoc, overEdgeSrc, pullback.lift_snd, comp_const]
  · have hw := whiskerLeft_twoCell (f := srcIncl q f) (g := F ≫ tgtIncl q f) a a₀ a₁ s
      (by rw [← Category.assoc, ι₀_comp, Category.assoc, a₀]; rfl)
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, a₁]; rfl)
    have hat (k : D.obj _⦋0⦌) : IsCoCartesianEdge (pullback.snd q (SSet.yonedaEquiv.symm f.edge))
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ s.hom ▷ Δ[1] ≫ a)) := by
      rw [component_whiskerRight]
      exact ha _
    refine bijective_comp_iso_comp'
      ((isFullInclusion_overEdgeTgt q f).bijective_whiskerRight (J := tgtIncl q f) (s ≫ F) t)
      (Bicategory.associator s F (tgtIncl q f)) ?_
    rw [hw]
    refine bijective_comp_of_coCartesian (isThin_stdSimplex 1) hp _ _ _ hat (Below.of_eq ?_)
    change (s.hom ≫ F.hom ≫ overEdgeTgt q f) ≫ pullback.snd _ _ =
      (t.hom ≫ overEdgeTgt q f) ≫ pullback.snd _ _
    simp only [Category.assoc, overEdgeTgt, pullback.lift_snd, comp_const]

/-- An inner fibration with Cartesian and coCartesian lifts of edges has a pushforward–pullback
adjunction for every edge of the base. -/
theorem nonempty_fiberAdjunction (hq : ∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 0 s = q.app _ c →
      ∃ e : C _⦋1⦌, C.δ 0 e = c ∧ q.app _ e = s ∧ SSet.IsCartesianEdge q e)
    (hq' : ∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 1 s = q.app _ c →
      ∃ e : C _⦋1⦌, C.δ 1 e = c ∧ q.app _ e = s ∧ IsCocartesianEdge q e) :
    Nonempty (FiberAdjunction q f) := by
  obtain ⟨F, h, hh, h₀, h₁, hc⟩ := exists_pushHomotopy f hq'
  obtain ⟨G, k, hk, k₀, k₁, kc⟩ := exists_pullHomotopy f hq
  have a₀ : ι₀ ≫ overEdgeLift q f h hh = (srcIncl q f).hom :=
    (overEdgeLift_zero q f h hh (𝟙 _) (h₀.trans (Category.id_comp _).symm)).trans
      (Category.id_comp _)
  have a₁ : ι₁ ≫ overEdgeLift q f h hh = (F ≫ tgtIncl q f).hom :=
    overEdgeLift_one q f h hh F.hom h₁
  have b₀ : ι₀ ≫ overEdgeLift q f k hk = (G ≫ srcIncl q f).hom :=
    overEdgeLift_zero q f k hk G.hom k₀
  have b₁ : ι₁ ≫ overEdgeLift q f k hk = (tgtIncl q f).hom :=
    (overEdgeLift_one q f k hk (𝟙 _) (k₁.trans (Category.id_comp _).symm)).trans
      (Category.id_comp _)
  obtain ⟨A, hA⟩ := exists_adjunction_of_transports f a₀ a₁ b₀ b₁
    (fun c n σ τ hσ hτ => by
      obtain ⟨⟨l⟩⟩ := isCocartesianEdge_pullback_snd _ (by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, overEdgeLift, pullback.lift_fst]
        exact hc c) n σ τ hτ ⟨hσ⟩
      exact ⟨l.l, l.fac_left, l.fac_right⟩)
    (fun c => isCartesianEdge_pullback_snd _ (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, overEdgeLift, pullback.lift_fst]
      exact kc c))
  exact ⟨{  push := F
            pull := G
            pushHomotopy := h
            pushHomotopy_over := hh
            pushHomotopy_zero := h₀
            pushHomotopy_one := h₁
            pushHomotopy_cocartesian := hc
            pullHomotopy := k
            pullHomotopy_over := hk
            pullHomotopy_zero := k₀
            pullHomotopy_one := k₁
            pullHomotopy_cartesian := kc
            adj := A
            unit_transport := (unit_transport_iff A.unit a₀ a₁ b₀ b₁).2 hA }⟩

end ComplementaryLemmas
