import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedCocone
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre

/-!
# Extending maps to sets from reduced algebras of finite type to all reduced algebras

Let a left fibration over reduced algebras take the subalgebras of finite type of every algebra
to a colimit.  A natural assignment of elements of a functor to sets to its points over the
algebras of finite type then extends to a map to the elements of the functor over all reduced
algebras.

See more: Lurie, *Higher topos theory*, Lemma 5.3.5.8.

## Main results

* `ReducedPoints.exists_edge_sub`: every point comes from a subalgebra of finite type.
* `ReducedPoints.exists_map_elements`: the extension.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open DerivedGeometry InfinityCat

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ nerve (RedAlg k)}

/-- A subalgebra of finite type as a vertex of the diagram. -/
abbrev subVertex (A : CommAlgCat.{u} k) (S : FGSubalgebra A) :
    (nerve (SubIndex A) : SSet.{u + 1}) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj S : SubIndex A)

/-- Every vertex of the diagram of subalgebras is one. -/
theorem exists_sub (A : CommAlgCat.{u} k) (v : (nerve (SubIndex A) : SSet.{u + 1}) _⦋0⦌) :
    ∃ S : FGSubalgebra A, v = subVertex A S := by
  obtain ⟨⟨S⟩, rfl⟩ := nerveEquiv.symm.surjective v
  exact ⟨S, rfl⟩

/-- An edge of the subalgebras is an inclusion. -/
theorem exists_eq_subEdge (A : CommAlgCat.{u} k) {S T : FGSubalgebra A}
    (e : SSet.Edge (X := (nerve (SubIndex A) : SSet.{u + 1})) (subVertex A S)
      (subVertex A T)) :
    ∃ h : S ≤ T, e = subEdge A h := by
  refine ⟨leOfHom (nerve.homEquiv e).down, SSet.Edge.ext ?_⟩
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  · exact congrArg (fun z => z.obj 0) e.src_eq
  · exact congrArg (fun z => z.obj 0) e.tgt_eq
  · exact ULift.ext _ _ (Subsingleton.elim _ _)

/-- The composite of two edges over the nerve of a category lies over the composite. -/
theorem exists_comp_edge {C : Type (u + 1)} [Category.{u} C] {q : P ⟶ nerve C}
    (hq : SSet.leftFibrations q) {x y z : P _⦋0⦌} (E : SSet.Edge x y) (E' : SSet.Edge y z)
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c} (hE : q.app _ E.edge = ComposableArrows.mk₁ f)
    (hE' : q.app _ E'.edge = ComposableArrows.mk₁ g) :
    ∃ E'' : SSet.Edge x z, q.app _ E''.edge = ComposableArrows.mk₁ (f ≫ g) := by
  have := hq.innerFibration
  have : SSet.Quasicategory P := SSet.quasicategory_of_innerFibration q
  have := SSet.quasicategory₂_truncation (E := P)
  let c₂ := SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.compStruct E.toTruncated E'.toTruncated)
  refine ⟨SSet.Edge.ofTruncated (E.toTruncated.comp E'.toTruncated), ?_⟩
  have hs : q.app _ c₂.simplex = ComposableArrows.mk₂ f g :=
    SSet.ext_two_of_isStrictSegal
      (by rw [← SSet.δ_naturality_apply, c₂.d₂]; exact hE.trans (nerve.δ₂_mk₂_eq f g).symm)
      (by rw [← SSet.δ_naturality_apply, c₂.d₀]; exact hE'.trans (nerve.δ₀_mk₂_eq f g).symm)
  refine (congrArg (q.app _) c₂.d₁.symm).trans ((SSet.δ_naturality_apply q 1 _).trans ?_)
  rw [hs]
  exact nerve.δ₁_mk₂_eq f g

/-- An edge over a composite factors through every lift of the first arrow. -/
theorem exists_factor_edge {C : Type (u + 1)} [Category.{u} C] {q : P ⟶ nerve C}
    (hq : SSet.leftFibrations q) {x y z : P _⦋0⦌} (E : SSet.Edge x y) (E' : SSet.Edge x z)
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c} (hE : q.app _ E.edge = ComposableArrows.mk₁ f)
    (hE' : q.app _ E'.edge = ComposableArrows.mk₁ (f ≫ g)) :
    ∃ E'' : SSet.Edge y z, q.app _ E''.edge = ComposableArrows.mk₁ g := by
  obtain ⟨τ, h₂, h₁, hτ⟩ := hq.exists_triangle E.edge E'.edge (ComposableArrows.mk₂ f g)
    (E.src_eq.trans E'.src_eq.symm) ((nerve.δ₂_mk₂_eq f g).trans hE.symm)
    ((nerve.δ₁_mk₂_eq f g).trans hE'.symm)
  refine ⟨SSet.Edge.mk (P.δ 0 τ) ?_ ?_, ?_⟩
  · exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (P.δ 0) h₂).trans E.tgt_eq)
  · exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (P.δ 0) h₁).trans E'.tgt_eq)
  · refine (SSet.δ_naturality_apply q 0 τ).trans ?_
    rw [hτ]
    exact nerve.δ₀_mk₂_eq f g

variable (hp : SSet.leftFibrations p)
  (hw : ∀ (A : CommAlgCat.{u} k) [IsReduced A], HigherCat.IsWeakEquivalence (pullback.fst
    (pullback.snd p (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀))

include hp hw in
/-- **Every point comes from a subalgebra of finite type.** -/
theorem exists_edge_sub (A : CommAlgCat.{u} k) [IsReduced A] (x : P _⦋0⦌)
    (hx : p.app _ x = nerveEquiv.symm (redObj A)) :
    ∃ (S : FGSubalgebra A) (x₀ : P _⦋0⦌) (E : SSet.Edge x₀ x),
      p.app _ E.edge = ComposableArrows.mk₁ (subLeg A S) := by
  have hend : SSet.ι₁ ≫ subCocone A = SSet.const (p.app _ x) := by rw [ι₁_subCocone, hx]
  have ht := SSet.Eventual.eventuallyTrivial_conePointsBase hp (exists_homotopy_const_sub A)
    (hw A) x hend
  let v₀ : (nerve (SubIndex A) : SSet.{u + 1}) _⦋0⦌ :=
    subVertex A ⟨⊥, Subalgebra.fg_bot⟩
  have hempty : ∀ (d : SimplexCategoryᵒᵖ) (x : (∂Δ[0] : SSet.{u + 1}).obj d), False :=
    fun d x => by simpa [SSet.boundary_zero] using x.2
  let u₀ : (∂Δ[0] : SSet.{u + 1}) ⟶ SSet.Eventual.conePoints p (subCocone A) x :=
    { app := fun d => ↾fun z => (hempty d z).elim
      naturality := fun d d' f => ConcreteCategory.hom_ext _ _ fun z => (hempty d z).elim }
  obtain ⟨k', e, H, U, -, -, -, -, w, -, -⟩ := ht 0 v₀ u₀ (SSet.const v₀) SSet.boundary.hom_ext₀
    (Category.comp_id _)
  let m := SSet.yonedaEquiv w
  obtain ⟨S, hS⟩ := exists_sub A
    ((SSet.Eventual.conePointsBase p (subCocone A) x).app _ m)
  obtain ⟨E, hE⟩ := SSet.Eventual.exists_edge_conePoints m
  rw [hS, homotopyEdge_subCocone] at hE
  exact ⟨S, _, E, hE⟩

variable {G : CommAlgCat.{u} k ⥤ Type u}
  (v : ∀ (B : RedAlg k), Algebra.FiniteType k B.obj → ∀ x : P _⦋0⦌,
    p.app _ x = nerveEquiv.symm B → G.obj B.obj)
  (hv : ∀ (B C : RedAlg k) (hB : Algebra.FiniteType k B.obj) (hC : Algebra.FiniteType k C.obj)
    (f : B ⟶ C) (x y : P _⦋0⦌) (E : SSet.Edge x y) (hx : p.app _ x = nerveEquiv.symm B)
    (hy : p.app _ y = nerveEquiv.symm C), p.app _ E.edge = ComposableArrows.mk₁ f →
      G.map f.hom (v B hB x hx) = v C hC y hy)

/-- The ends of an edge over an arrow lie over its ends. -/
theorem app_ends {x y : P _⦋0⦌} (E : SSet.Edge x y) {B C : RedAlg k} {f : B ⟶ C}
    (h : p.app _ E.edge = ComposableArrows.mk₁ f) :
    p.app _ x = nerveEquiv.symm B ∧ p.app _ y = nerveEquiv.symm C := by
  constructor
  · rw [← E.src_eq, SSet.δ_naturality_apply, h]
    exact (nerve.edgeMk f).src_eq
  · rw [← E.tgt_eq, SSet.δ_naturality_apply, h]
    exact (nerve.edgeMk f).tgt_eq

/-- The element at a point given by a start over a subalgebra. -/
def subValue (A : CommAlgCat.{u} k) [IsReduced A] (S : FGSubalgebra A) {x₀ x : P _⦋0⦌}
    (E : SSet.Edge x₀ x) (hE : p.app _ E.edge = ComposableArrows.mk₁ (subLeg A S)) : G.obj A :=
  G.map (subLeg A S).hom (v (subRed A S) (finiteType_diagram A S) x₀ (app_ends E hE).1)

include hp hw hv in
/-- The element does not depend on the start. -/
theorem subValue_eq (A : CommAlgCat.{u} k) [IsReduced A] {x : P _⦋0⦌}
    (hx : p.app _ x = nerveEquiv.symm (redObj A))
    (S : FGSubalgebra A) {x₀ : P _⦋0⦌} (E : SSet.Edge x₀ x)
    (hE : p.app _ E.edge = ComposableArrows.mk₁ (subLeg A S))
    (S' : FGSubalgebra A) {x₀' : P _⦋0⦌} (E' : SSet.Edge x₀' x)
    (hE' : p.app _ E'.edge = ComposableArrows.mk₁ (subLeg A S')) :
    subValue v A S E hE = subValue v A S' E' hE' := by
  have hend : SSet.ι₁ ≫ subCocone A = SSet.const (p.app _ x) := by rw [ι₁_subCocone, hx]
  have hK := exists_homotopy_const_sub A
  have hq := SSet.Eventual.leftFibrations_conePointsBase (h := subCocone A) hp hend
  have ht := SSet.Eventual.eventuallyTrivial_conePointsBase hp hK (hw A) x hend
  let C := SSet.Eventual.conePoints p (subCocone A) x
  let base := SSet.Eventual.conePointsBase p (subCocone A) x
  let st := SSet.Eventual.conePointsStart p (subCocone A) x
  -- the value at a path
  have hm : ∀ m : C _⦋0⦌, ∃ c : G.obj A, ∀ (S : FGSubalgebra A)
      (hS : base.app _ m = subVertex A S)
      (h₀ : p.app _ (st.app _ m) = nerveEquiv.symm (subRed A S)),
      G.map (subLeg A S).hom (v (subRed A S) (finiteType_diagram A S) (st.app _ m) h₀) = c := by
    intro m
    obtain ⟨S, hS⟩ := exists_sub A (base.app _ m)
    obtain ⟨E, hE⟩ := SSet.Eventual.exists_edge_conePoints m
    rw [show (SSet.Eventual.conePointsBase p (subCocone A) x).app _ m = _ from hS,
      homotopyEdge_subCocone] at hE
    refine ⟨subValue v A S E hE, fun S₁ hS₁ h₀ => ?_⟩
    obtain rfl : S₁ = S :=
      congrArg ULift.down ((nerveEquiv (C := SubIndex A)).symm.injective (hS₁.symm.trans hS))
    rfl
  choose val hval using hm
  -- edges keep the value
  have hedge : ∀ {m m' : C _⦋0⦌}, SSet.Edge m m' → val m = val m' := by
    intro m m' e
    obtain ⟨S, hS⟩ := exists_sub A (base.app _ m)
    obtain ⟨T, hT⟩ := exists_sub A (base.app _ m')
    let e' : SSet.Edge (X := (nerve (SubIndex A) : SSet.{u + 1}))
        (subVertex A S) (subVertex A T) :=
      (e.map base).ofEq hS hT
    obtain ⟨h, he⟩ := exists_eq_subEdge A e'
    have hF : p.app _ (e.map st).edge = ComposableArrows.mk₁ (subRedMap A h) := by
      change (st ≫ p).app _ e.edge = _
      rw [SSet.Eventual.conePointsStart_comp, ← ι₀_subCocone_subEdge A h, ← he]
      rfl
    rw [← hval m S hS (app_ends _ hF).1, ← hval m' T hT (app_ends _ hF).2,
      ← hv _ _ (finiteType_diagram A S) (finiteType_diagram A T) (subRedMap A h) _ _
        (e.map st) (app_ends _ hF).1 (app_ends _ hF).2 hF]
    refine Eq.trans ?_ (Functor.map_comp_apply G (subRedMap A h).hom (subLeg A T).hom _)
    rfl
  -- two paths over one subalgebra have one value
  have hsame : ∀ (T : FGSubalgebra A) (m m' : C _⦋0⦌),
      base.app _ m = subVertex A T →
      base.app _ m' = subVertex A T → val m = val m' := by
    intro T m m' hm hm'
    obtain ⟨σ, h₀, h₁⟩ := InfinityCat.exists_boundary_one m m'
    have hσ : σ ≫ base = SSet.const (subVertex A T) :=
      SSet.boundary.hom_ext fun j => SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        have hj : SSet.yonedaEquiv (SSet.boundary.ι.{u + 1} j) =
            boundaryVertex 0 (j.succAbove 0) :=
          (congrArg ((SSet.boundary.ι.{u + 1} j).app _)
            (SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))).trans
            (boundary_ι_app_vertex 0 j 0)
        rw [hj]
        fin_cases j
        · exact (congrArg (base.app _) h₁).trans (hm'.trans (const_app_zero _ _).symm)
        · exact (congrArg (base.app _) h₀).trans (hm.trans (const_app_zero _ _).symm))
    obtain ⟨k', e, H, U, -, -, -, hU₀, w, hwi, -⟩ := ht 1 _ σ
      (SSet.const (subVertex A T)) (hσ.trans (SSet.comp_const _ _).symm)
      (Category.comp_id _)
    have key : ∀ a : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌,
        val (σ.app _ a) = val (w.app _ (∂Δ[1].ι.app _ a)) := fun a => by
      rw [← hU₀, ← NatTrans.comp_app_apply ∂Δ[1].ι w, hwi]
      exact hedge (homotopyEdge U a)
    rw [← h₀, ← h₁, key, key]
    exact hedge ((SSet.Edge.mk (SSet.yonedaEquiv w) (δ_one_yonedaEquiv w)
      (δ_zero_yonedaEquiv w)).ofEq
      (congrArg (w.app _) rfl) (congrArg (w.app _) rfl))
  -- move both starts to one subalgebra
  obtain ⟨T, hST, hS'T⟩ := exists_ge_ge S S'
  have hmove : ∀ (S₀ : FGSubalgebra A) {y₀ : P _⦋0⦌} (E₀ : SSet.Edge y₀ x)
      (hE₀ : p.app _ E₀.edge = ComposableArrows.mk₁ (subLeg A S₀)), S₀ ≤ T →
      ∃ m : C _⦋0⦌, base.app _ m = subVertex A T ∧
        val m = subValue v A S₀ E₀ hE₀ := by
    intro S₀ y₀ E₀ hE₀ hle
    obtain ⟨m, hmb, hms⟩ := SSet.Eventual.exists_conePoints (h := subCocone A) E₀
      (k := subVertex A S₀) (hE₀.trans (homotopyEdge_subCocone A S₀).symm)
    obtain ⟨m', e, hm', -⟩ := hq.exists_edge_lift m ((subEdge A hle).ofEq hmb.symm rfl)
    refine ⟨m', hm', (hedge e).symm.trans ?_⟩
    have hv₀ : ∀ (z : P _⦋0⦌) (hz : p.app _ z = nerveEquiv.symm (subRed A S₀)), z = y₀ →
        G.map (subLeg A S₀).hom (v (subRed A S₀) (finiteType_diagram A S₀) z hz) =
          subValue v A S₀ E₀ hE₀ := by
      rintro z hz rfl
      rfl
    rw [← hval m S₀ hmb (by rw [hms]; exact (app_ends E₀ hE₀).1)]
    exact hv₀ _ _ hms
  obtain ⟨m, hm, hmv⟩ := hmove S E hE hST
  obtain ⟨m', hm', hm'v⟩ := hmove S' E' hE' hS'T
  rw [← hmv, ← hm'v]
  exact hsame T m m' hm hm'

include hp hw hv in
/-- **The extension.**  A natural assignment of elements of a functor to sets to the points over
the reduced algebras of finite type extends to all reduced algebras. -/
theorem exists_map_elements :
    ∃ η : P ⟶ (nerve ((reducedAlgebras k).ι ⋙ G).Elements : SSet.{u + 1}),
      η ≫ nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G)) = p ∧
        ∀ (B : RedAlg k) (hB : Algebra.FiniteType k B.obj) (x : P _⦋0⦌)
          (hx : p.app _ x = nerveEquiv.symm B),
          η.app _ x =
            nerveEquiv.symm (((reducedAlgebras k).ι ⋙ G).elementsMk B (v B hB x hx)) := by
  let F : RedAlg k ⥤ Type u := (reducedAlgebras k).ι ⋙ G
  have hd := isDiscreteLeftFibration_elements_small F
  have hat : ∀ x : P _⦋0⦌, p.app _ x = nerveEquiv.symm (nerveEquiv (p.app _ x)) := fun x =>
    (Equiv.symm_apply_apply _ _).symm
  -- values at all points
  have hex : ∀ (B : RedAlg k) (x : P _⦋0⦌), p.app _ x = nerveEquiv.symm B →
      ∃ c : F.obj B, ∀ (S : FGSubalgebra B.obj) (x₀ : P _⦋0⦌) (E : SSet.Edge x₀ x)
        (hE : letI := B.property; p.app _ E.edge = ComposableArrows.mk₁ (subLeg B.obj S)),
        (letI := B.property; subValue v B.obj S E hE) = c := by
    intro B x hx
    let _ : IsReduced B.obj := B.property
    obtain ⟨S, x₀, E, hE⟩ := exists_edge_sub hp hw B.obj x hx
    exact ⟨subValue v B.obj S E hE, fun S' x₀' E' hE' =>
      subValue_eq hp hw v hv B.obj hx S' E' hE' S E hE⟩
  choose val hval using hex
  -- naturality
  have hnat : ∀ (B C : RedAlg k) (f : B ⟶ C) (x y : P _⦋0⦌) (E : SSet.Edge x y)
      (hx : p.app _ x = nerveEquiv.symm B) (hy : p.app _ y = nerveEquiv.symm C),
      p.app _ E.edge = ComposableArrows.mk₁ f → F.map f (val B x hx) = val C y hy := by
    intro B C f x y E hx hy hE
    let _ : IsReduced B.obj := B.property
    let _ : IsReduced C.obj := C.property
    obtain ⟨S, x₀, E₀, hE₀⟩ := exists_edge_sub hp hw B.obj x hx
    let S' : FGSubalgebra C.obj := ⟨S.1.map f.hom.hom, S.2.map f.hom.hom⟩
    let φ : subRed B.obj S ⟶ subRed C.obj S' := ObjectProperty.homMk
      (CommAlgCat.ofHom ((f.hom.hom.comp S.1.val).codRestrict S'.1 fun b => ⟨b.1, b.2, rfl⟩))
    have hφ : φ ≫ subLeg C.obj S' = subLeg B.obj S ≫ f :=
      ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
    obtain ⟨E', hE'⟩ := exists_comp_edge hp E₀ E hE₀ hE
    obtain ⟨x₁, E₁, hx₁, hE₁⟩ := hp.exists_edge_lift x₀
      ((nerve.edgeMk φ).ofEq (app_ends E₀ hE₀).1.symm rfl)
    obtain ⟨E₂, hE₂⟩ := exists_factor_edge hp E₁ E' (f := φ) (g := subLeg C.obj S') hE₁
      (by rw [hφ]; exact hE')
    rw [← hval B x hx S x₀ E₀ hE₀, ← hval C y hy S' x₁ E₂ hE₂]
    refine Eq.trans ?_ (congrArg (G.map (subLeg C.obj S').hom)
      (hv _ _ (finiteType_diagram B.obj S) (finiteType_diagram C.obj S') φ x₀ x₁ E₁
        (app_ends E₀ hE₀).1 (app_ends E₂ hE₂).1 hE₁))
    exact ((Functor.map_comp_apply G _ _ _).symm.trans
      ((congrArg (fun g => G.map g _) (congrArg (fun g => g.hom) hφ.symm)).trans
        (Functor.map_comp_apply G _ _ _)))
  let e : P _⦋0⦌ → (nerve F.Elements : SSet.{u + 1}) _⦋0⦌ := fun x =>
    nerveEquiv.symm (F.elementsMk _ (val _ x (hat x)))
  have heq : ∀ (B : RedAlg k) (x : P _⦋0⦌) (hx : p.app _ x = nerveEquiv.symm B),
      e x = nerveEquiv.symm (F.elementsMk B (val B x hx)) := by
    intro B x hx
    obtain rfl : B = nerveEquiv (p.app _ x) :=
      (Equiv.symm_apply_eq _).1 hx.symm
    rfl
  have he : ∀ x, (nerveMap (CategoryOfElements.π F)).app _ (e x) = p.app _ x := fun x =>
    (ComposableArrows.ext₀ rfl).trans (hat x).symm
  refine ⟨hd.liftMap p e he ?_, hd.liftMap_comp p e he _, fun B hB x hx => ?_⟩
  · intro f
    let E : SSet.Edge (vertexOf f 0) (vertexOf f 1) :=
      SSet.Edge.mk f (vertexOf_zero_one f).symm (vertexOf_last_one f).symm
    obtain ⟨g, hg⟩ := exists_eq_mk₁ (p.app _ E.edge)
      ((SSet.δ_naturality_apply p 1 E.edge).symm.trans ((congrArg (p.app _) E.src_eq).trans
        (hat _)))
      ((SSet.δ_naturality_apply p 0 E.edge).symm.trans ((congrArg (p.app _) E.tgt_eq).trans
        (hat _)))
    let L := nerve.edgeMk (CategoryOfElements.homMk (F.elementsMk _ (val _ _ (hat (vertexOf f 0))))
      (F.elementsMk _ (val _ _ (hat (vertexOf f 1)))) g (hnat _ _ g _ _ E _ _ hg))
    have hL : hd.liftSimplex p e he f = L.edge := by
      refine hd.simplex_ext ?_ ?_
      · rw [hd.app_liftSimplex]
        exact hg.trans (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm)
      · rw [hd.start_liftSimplex, vertexOf_zero_one L.edge, L.src_eq]
    rw [hL]
    exact (vertexOf_last_one _).trans L.tgt_eq
  · rw [hd.liftMap_app_vertex, heq B x hx]
    refine congrArg (fun c => nerveEquiv.symm (F.elementsMk B c)) ?_
    let _ : IsReduced B.obj := B.property
    obtain ⟨S, x₀, E, hE⟩ := exists_edge_sub hp hw B.obj x hx
    rw [← hval B x hx S x₀ E hE]
    exact hv _ _ (finiteType_diagram B.obj S) hB (subLeg B.obj S) x₀ x E _ hx hE

end ReducedPoints

end
