import Canon.Bridge.Proofs.DerivedGeometry.ProductPreserving.Colimits
import Canon.DerivedGeometry.CotangentComplex.Proofs.FreeGenerators
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.DerivationArrows
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.InitialTriangle
import Canon.Lemmas.InfinityCat.PrRLimits.InitialHom
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Arrows out of the triangle of an algebra over the ground ring

The ground ring is strongly initial among animated algebras, as maps out of it are classes of
points of a contractible space.  So arrows from the triangle `k ⟶ B ⟶ B` to a triangle of
animated algebras are determined by the map at the middle vertices.

## Main results

* `DerivedGeometry.FreeAlgebra.isStronglyInitial_ofAlgebra`.
* `DerivedGeometry.FreeAlgebra.homMk_eq_of_middle`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat InfinityCat.FunctorNerve
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.FreeAlgebra

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Equal simplices with the same classes have the same classes between renamed ends. -/
theorem homMk_eq_of_edge_eq {S : SSet.{u}} {a b a' b' : S _⦋0⦌} {e₁ e₂ : SSet.Edge a b}
    {e₁' e₂' : SSet.Edge a' b'} (h₁ : e₁'.edge = e₁.edge) (h₂ : e₂'.edge = e₂.edge)
    (h : HomotopyCategory.homMk e₁.toTruncated = HomotopyCategory.homMk e₂.toTruncated) :
    HomotopyCategory.homMk e₁'.toTruncated = HomotopyCategory.homMk e₂'.toTruncated := by
  obtain rfl : a = a' := e₁.src_eq.symm.trans ((congrArg _ h₁.symm).trans e₁'.src_eq)
  obtain rfl : b = b' := e₁.tgt_eq.symm.trans ((congrArg _ h₁.symm).trans e₁'.tgt_eq)
  rwa [SSet.Edge.ext h₁, SSet.Edge.ext h₂]

/-- A strongly initial vertex is initial over the point. -/
theorem isInitialOver_point {X : SSet.{u}} {x : X _⦋0⦌} (hx : IsStronglyInitial x) :
    IsInitialOver (SSet.stdSimplex.isTerminalObj₀.from X) x := fun n σ _ _ h =>
  (hx n σ h).imp fun _ hl => ⟨hl, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Edges out of a strongly initial vertex with the same ends are homotopic. -/
theorem homMk_eq_of_isStronglyInitial {X : SSet.{u}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    (hx : IsStronglyInitial x) (e e' : SSet.Edge x y) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  have := HomInitial.quasicategory_point.{u}
  refine ((isInitialOver_point hx).bijective_map y).1 ?_
  exact congrArg (fun d => HomotopyCategory.homMk d) (SSet.Truncated.Edge.ext
    (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- The value at a vertex of the map of a vertex of maps. -/
theorem homVertexEquiv_symm_app_vertex {K E : SSet.{u}} (z : ((ihom K).obj E) _⦋0⦌)
    (v : K _⦋0⦌) :
    ((homVertexEquiv K E).symm z).app _ v = (SSet.evalAt E v).app _ z := by
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry (𝟙 ((ihom K).obj E)) z
  rw [NatTrans.id_app, ConcreteCategory.id_apply] at h
  rw [h, MonoidalClosed.uncurry_id_eq_ev]
  change ((ihom.ev K).app E).app _ ((v, (SSet.const z : K ⟶ (ihom K).obj E).app _ v) : _ × _) =
    ((ihom.ev K).app E).app _ (((SSet.const v : (ihom K).obj E ⟶ K).app _ z, z) : _ × _)
  rw [MapSpace.const_app_vertex, MapSpace.const_app_vertex]

/-- Composition with a map commutes with evaluation. -/
theorem map_evalAt {K E E' : SSet.{u}} (φ : E ⟶ E') (v : K _⦋0⦌) :
    (ihom K).map φ ≫ SSet.evalAt E' v = SSet.evalAt E v ≫ φ := by
  rw [SSet.evalAt, SSet.evalAt, Category.assoc]
  ext n x
  rfl

/-- A vertex with maps to and from a strongly initial one and only one endomorphism is strongly
initial. -/
theorem isStronglyInitial_of_endo {X : SSet.{u}} [SSet.Quasicategory X] {i x : X _⦋0⦌}
    (hi : IsStronglyInitial i) (a : SSet.Edge i x) (b : SSet.Edge x i)
    (hx : ∀ r : SSet.Edge x x, HomotopyCategory.homMk r.toTruncated =
      HomotopyCategory.homMk (SSet.Edge.id x).toTruncated) : IsStronglyInitial x := by
  obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated)
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk b.toTruncated ≫ HomotopyCategory.homMk a.toTruncated)
  have h₁ : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated = 𝟙 _ :=
    hl.symm.trans ((homMk_eq_of_isStronglyInitial hi l (SSet.Edge.id i)).trans
      (HomotopyCategory.homMk_id _))
  have h₂ : HomotopyCategory.homMk b.toTruncated ≫ HomotopyCategory.homMk a.toTruncated = 𝟙 _ :=
    hr.symm.trans ((hx r).trans (HomotopyCategory.homMk_id _))
  have : IsIso (HomotopyCategory.homMk a.toTruncated) := ⟨_, h₁, h₂⟩
  obtain ⟨I⟩ := (SSet.isInvertibleEdge_iff_isIso_homMk a).2 this
  exact hi.of_invStruct (e := a) (I.ofEq rfl)

/-- An edge of the target of a full inclusion between images comes from an edge. -/
theorem exists_map_eq_of_isFullInclusion {S X : SSet.{u}} {i : S ⟶ X} (hi : SSet.IsFullInclusion i)
    {a b : S _⦋0⦌} (e : SSet.Edge (i.app _ a) (i.app _ b)) :
    ∃ e' : SSet.Edge a b, e'.map i = e := by
  obtain ⟨g, hg⟩ := hi.exists_lift (SSet.yonedaEquiv.symm e.edge) fun t => by
    obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    exacts [⟨a, (SSet.Edge.yonedaEquiv_symm_app_zero e).symm⟩,
      ⟨b, (SSet.Edge.yonedaEquiv_symm_app_one e).symm⟩]
  have he : i.app _ (SSet.yonedaEquiv g) = e.edge := by
    rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  exact ⟨SSet.Edge.mk (SSet.yonedaEquiv g)
    (hi.app_injective ((NatTrans.naturality_apply i _ _).trans
      ((congrArg _ he).trans e.src_eq)))
    (hi.app_injective ((NatTrans.naturality_apply i _ _).trans
      ((congrArg _ he).trans e.tgt_eq))), SSet.Edge.ext he⟩

/-- A triangle in a full subcategory out of a strongly initial vertex whose last edge is
constant: arrows out of it are determined in the middle. -/
theorem homMk_eq_of_middle_fullSubcomplex {X : SSet.{u}} [SSet.Quasicategory X] (S : Set (X _⦋0⦌))
    {f : ((ihom (Δ[1] : SSet.{u})).obj (fullSubcomplex X S : SSet.{u})) _⦋0⦌}
    (hf : IsStronglyInitial ((SSet.evalAt (fullSubcomplex X S : SSet.{u})
      (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ f))
    {c T : ((ihom (Δ[2] : SSet.{u})).obj X) _⦋0⦌}
    (hc : ((ihom (Δ[2] : SSet.{u})).map (fullSubcomplex X S).ι).app _
      (((pre (SSet.stdSimplex.σ (1 : Fin 2))).app (fullSubcomplex X S : SSet.{u})).app _ f) = c)
    (hT : ∀ v, ∃ s, (fullSubcomplex X S).ι.app _ s = (SSet.evalAt X v).app _ T)
    {h h' : SSet.Edge c T}
    (e : HomotopyCategory.homMk
        (h.map (SSet.evalAt X (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)))).toTruncated =
      HomotopyCategory.homMk
        (h'.map (SSet.evalAt X (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)))).toTruncated) :
    HomotopyCategory.homMk h.toTruncated = HomotopyCategory.homMk h'.toTruncated := by
  let A : SSet.{u} := (fullSubcomplex X S : SSet.{u})
  let i := (ihom (Δ[2] : SSet.{u})).map (fullSubcomplex X S).ι
  have hi : SSet.IsFullInclusion i :=
    (SSet.isFullInclusion_infinityCat_fullSubcomplex S).ihom _
  let c' : ((ihom (Δ[2] : SSet.{u})).obj A) _⦋0⦌ :=
    ((pre (SSet.stdSimplex.σ (1 : Fin 2))).app A).app _ f
  obtain ⟨T', hT'⟩ := (SSet.isFullInclusion_infinityCat_fullSubcomplex S).exists_ihom_app_eq
    (K := (Δ[2] : SSet.{u})) T fun v => by
      obtain ⟨s, hs⟩ := hT v
      refine ⟨s, hs.trans ?_⟩
      change ((ihom.ev (Δ[2] : SSet.{u})).app X).app _
        (((SSet.const v : (ihom Δ[2]).obj X ⟶ Δ[2]).app _ T, T) : _ × _) = _
      rw [MapSpace.const_app_vertex]
  obtain ⟨g, hg⟩ := exists_map_eq_of_isFullInclusion hi (h.ofEq hc.symm hT'.symm)
  obtain ⟨g', hg'⟩ := exists_map_eq_of_isFullInclusion hi (h'.ofEq hc.symm hT'.symm)
  have hge : i.app _ g.edge = h.edge := congrArg SSet.Edge.edge hg
  have hge' : i.app _ g'.edge = h'.edge := congrArg SSet.Edge.edge hg'
  -- the middle maps are homotopic in the subcategory
  let v₁ : (Δ[2] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  have hev : ∀ x : ((ihom (Δ[2] : SSet.{u})).obj A) _⦋1⦌,
      (fullSubcomplex X S).ι.app _ ((SSet.evalAt A v₁).app _ x) =
        (SSet.evalAt X v₁).app _ (i.app _ x) := fun x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (map_evalAt (fullSubcomplex X S).ι v₁)
      (op ⦋1⦌)) x).symm
  have hmid : HomotopyCategory.homMk (g.map (SSet.evalAt A v₁)).toTruncated =
      HomotopyCategory.homMk (g'.map (SSet.evalAt A v₁)).toTruncated :=
    InfinityCat.homMk_eq_of_map_ι_eq (homMk_eq_of_edge_eq
      ((hev g.edge).trans (congrArg _ hge)) ((hev g'.edge).trans (congrArg _ hge')) e)
  -- the triangle is initial over its middle vertex
  have hz₀ : IsStronglyInitial (((homVertexEquiv Δ[2] A).symm c').app _
      (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    refine (congrArg IsStronglyInitial ?_).mpr hf
    rw [homVertexEquiv_symm_pre_app, ← homVertexEquiv_symm_app_vertex]
    exact congrArg (((homVertexEquiv Δ[1] A).symm f).app _)
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  let b : A _⦋0⦌ := ((homVertexEquiv Δ[1] A).symm f).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)
  have hz : SSet.stdSimplex.δ 0 ≫ (homVertexEquiv Δ[2] A).symm c' = SSet.const b := by
    have e : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
      refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => ?_)
      fin_cases j <;> rfl
    rw [homVertexEquiv_symm_pre_app, reassoc_of% e, SSet.const_comp]
  have hgg := ((isInitialOver_evalAt_middle b hz₀ hz).bijective_map T').1 (a₁ :=
    HomotopyCategory.homMk g.toTruncated) (a₂ := HomotopyCategory.homMk g'.toTruncated) hmid
  refine homMk_eq_of_edge_eq (e₁ := g.map i) (e₂ := g'.map i) hge.symm hge'.symm ?_
  exact congrArg ((mapHomotopyCategory ((SSet.truncation 2).map i)).map) hgg

variable {k : Type u} [CommRing k]

/-- The unit is the only point of the ground ring on no variables, and it represents it. -/
theorem bijective_groundPoint (y : (PolynomialAlgebraCat k)ᵒᵖ) :
    Function.Bijective fun g : op (⟨0⟩ : PolynomialAlgebraCat k) ⟶ y =>
      (PolynomialAlgebraCat.points k).map g (MvPolynomial.aeval fun i : Fin 0 => i.elim0) := by
  let e : MvPolynomial (Fin 0) k ≃ₐ[k] k := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
  let p : MvPolynomial (Fin 0) k →ₐ[k] k := MvPolynomial.aeval fun i : Fin 0 => i.elim0
  have hp : p = e.toAlgHom := MvPolynomial.algHom_ext fun i => i.elim0
  refine ⟨fun g g' h => Quiver.Hom.unop_inj (AlgHom.ext fun x => e.injective ?_), fun x => ?_⟩
  · have h' : p.comp g.unop = p.comp g'.unop := h
    rw [hp] at h'
    exact AlgHom.congr_fun h' x
  · refine ⟨Quiver.Hom.op (e.symm.toAlgHom.comp
      (show y.unop.Ring →ₐ[k] k from x)), ?_⟩
    change p.comp (e.symm.toAlgHom.comp _) = _
    rw [hp]
    exact AlgHom.ext fun z => e.apply_symm_apply _

/-- Into a product-preserving functor there is exactly one class of edges out of the ground
ring. -/
theorem homMk_eq_of_ofAlgebra {Z : (animatedAlgebras k) _⦋0⦌}
    (e e' : SSet.Edge (animatedAlgebras.ofAlgebra k) Z) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  refine InfinityCat.homMk_eq_of_map_ι_eq ?_
  have hu := isUniversalArrow_elementEdge (PolynomialAlgebraCat.points (k := k) k) ⟨0⟩
    (MvPolynomial.aeval fun i : Fin 0 => i.elim0) bijective_groundPoint
  refine (hu.bijective_homMk Z.1).1 ?_
  have hp := ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 Z.2).1
  have hT := ((takesToPoint_iff_isHomotopyProduct _ _).1 hp).congr
    (SSet.evalAt_app_eq_homOfVertex_app Z.1 (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))
    (a' := fun s : PEmpty.{u + 2} => PEmpty.elim s) (e' := fun s => PEmpty.elim s)
    (fun s => s.elim) fun s => s.elim
  exact (hT _).1 (funext fun s => s.elim)

/-- An edge out of the ground ring. -/
theorem nonempty_edge_ofAlgebra (Z : (animatedAlgebras k) _⦋0⦌) :
    Nonempty (SSet.Edge (animatedAlgebras.ofAlgebra k) Z) := by
  have hu := isUniversalArrow_elementEdge (PolynomialAlgebraCat.points (k := k) k) ⟨0⟩
    (MvPolynomial.aeval fun i : Fin 0 => i.elim0) bijective_groundPoint
  have hp := ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 Z.2).1
  have hT := ((takesToPoint_iff_isHomotopyProduct _ _).1 hp).congr
    (SSet.evalAt_app_eq_homOfVertex_app Z.1 (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))
    (a' := fun s : PEmpty.{u + 2} => PEmpty.elim s) (e' := fun s => PEmpty.elim s)
    (fun s => s.elim) fun s => s.elim
  obtain ⟨v, -⟩ := (hT SSet.kanComplexNerve.point.{u}).2 fun s => s.elim
  obtain ⟨m, -⟩ := (hu.bijective_homMk Z.1).2 v
  obtain ⟨m, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨e, -⟩ := InfinityCat.exists_map_ι_eq (x := animatedAlgebras.ofAlgebra k) (y := Z) m
  exact ⟨e⟩

/-- **The ground ring is strongly initial among animated algebras.** -/
theorem isStronglyInitial_ofAlgebra :
    IsStronglyInitial (animatedAlgebras.ofAlgebra k : (animatedAlgebras k) _⦋0⦌) := by
  let K : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
  have he : ∀ n, IsEmpty (K.obj n) := fun n => ⟨fun x => x.2.elim⟩
  have := he (op ⦋0⦌)
  obtain ⟨i, hi⟩ := hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty.1
    (animatedAlgebras.hasColimitsOfShape k (K := K) fun n =>
      have := he n
      small_of_injective (β := PUnit.{u + 1}) (f := fun x => (he n).elim x)
        fun x => (he n).elim x)
  obtain ⟨a⟩ := hi.nonempty_edge (animatedAlgebras.ofAlgebra k)
  obtain ⟨b⟩ := nonempty_edge_ofAlgebra (k := k) i
  exact isStronglyInitial_of_endo hi a b fun r => homMk_eq_of_ofAlgebra r _

variable {f : (animatedAlgebraMaps k) _⦋0⦌}

/-- **Arrows out of the triangle of an algebra over the ground ring are determined in the
middle.** -/
theorem homMk_eq_of_middle
    (hf : IsStronglyInitial
      ((SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ f))
    {T : ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) _⦋0⦌}
    (hT : ∀ v, ∃ s, (animatedAlgebras.ι k).app _ s =
      (SSet.evalAt (algebraPresheaves k) v).app _ T)
    {h h' : SSet.Edge (SSet.diagramVertex (Cotangent.topTriangle f)) T}
    (e : HomotopyCategory.homMk (h.map (SSet.evalAt (algebraPresheaves k)
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)))).toTruncated =
      HomotopyCategory.homMk (h'.map (SSet.evalAt (algebraPresheaves k)
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)))).toTruncated) :
    HomotopyCategory.homMk h.toTruncated = HomotopyCategory.homMk h'.toTruncated := by
  have hc : ((ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _
      (((pre (SSet.stdSimplex.σ (1 : Fin 2))).app (animatedAlgebras k)).app _ f) =
        SSet.diagramVertex (Cotangent.topTriangle f) := by
    rw [← Cotangent.mapTriangle_app, Cotangent.mapTriangle, NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, ← (pre (SSet.stdSimplex.σ (1 : Fin 2))).naturality]
    rfl
  exact homMk_eq_of_middle_fullSubcomplex
    (X := algebraPresheaves k) {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)}
    (f := f) (c := SSet.diagramVertex (Cotangent.topTriangle f)) (T := T) hf hc hT e

end DerivedGeometry.FreeAlgebra
