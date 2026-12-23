import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitBaseModels
import Canon.Lemmas.DerivedGeometry.Postnikov.UnderCones
import Canon.Lemmas.DerivedGeometry.Postnikov.ZeroStage
import Canon.Lemmas.InfinityCat.CospanLifts
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalSectionExtension
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.TowerLifts

/-!
# Lifting points along the Postnikov tower

Let `f : P ⟶ Q` be a map of Postnikov local left fibrations over animated algebras which is itself
a left fibration, `A` a semifree connective algebra and `q` a point of `Q` over `A`.  A point of
`P` over the image of `q` at the stage `0` comes from one over `q` as soon as, over the split
extensions `T ⊕ N[n + 2]`, the fibre of `f` over the zero section of a point sees one component
for each component of the fibre over that point.  The lift climbs the tower by its squares and
then extends to the limit.

## Main definitions and results

* `DerivedGeometry.InjectiveAtZeroSections`: the hypothesis on split extensions.
* `DerivedGeometry.exists_transports_postnikovMap`: the lift.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat
open SSet (leftFibrations hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SSet

variable {C B : SSet.{u}}

/-- Two edges out of a point of a left fibration with images in one class differ by an invertible
class between their ends. -/
theorem leftFibrations.exists_isIso_factor [Quasicategory B] [Quasicategory C] {p : C ⟶ B}
    (hp : leftFibrations p) {x y z : C _⦋0⦌} (ε : Edge x y) (η : Edge x z) {a b : B _⦋0⦌}
    (e e' : Edge a b) (hε : p.app _ ε.edge = e.edge) (hη : p.app _ η.edge = e'.edge)
    (h : edgeClass e = edgeClass e') :
    ∃ c : hoObj y ⟶ hoObj z, IsIso c ∧ edgeClass ε ≫ c = edgeClass η := by
  obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff e (Edge.id b) e').2
    ((congrArg (edgeClass e ≫ ·) (HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans h))
  obtain ⟨τ, h₂, h₁, hτ⟩ := hp.exists_triangle ε.edge η.edge s.simplex
    (ε.src_eq.trans η.src_eq.symm) (s.d₂.trans hε.symm) (s.d₁.trans hη.symm)
  let δ : Edge y z := Edge.mk (C.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (C.δ 0) h₂).trans ε.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (C.δ 0) h₁).trans η.tgt_eq))
  have hδ : p.app _ δ.edge = (Edge.id b).edge :=
    (δ_naturality_apply p 0 τ).trans ((congrArg (B.δ 0) hτ).trans s.d₀)
  have hb : B.IsInvertibleEdge (Edge.id b).edge :=
    (isInvertibleEdge_iff_isIso_homMk _).2
      ((congrArg IsIso (HomotopyCategory.homMk_id (V := (truncation 2).obj B) b)).mpr
        inferInstance)
  refine ⟨edgeClass δ, (isInvertibleEdge_iff_isIso_homMk δ).1
    (hp.isInvertibleEdge_of_map (by rw [hδ]; exact hb)), ?_⟩
  exact (InfinityCat.TwoCells.nonempty_compStruct_iff ε δ η).1 ⟨Edge.CompStruct.mk τ h₂ rfl h₁⟩

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {P Q : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The fibre of a map over a point of its target. -/
abbrev pointFibre (f : P ⟶ Q) (v : Q.left _⦋0⦌) : SSet.{u + 1} :=
  pullback (Over.mk f.left).hom (SSet.const (X := Δ[0]) v)

/-- The image of a point of a fibre in the source. -/
abbrev fibreImage {f : P ⟶ Q} {v : Q.left _⦋0⦌} (x : (pointFibre f v) _⦋0⦌) : P.left _⦋0⦌ :=
  (pullback.fst _ _ : pointFibre f v ⟶ (Over.mk f.left).left).app _ x

/-- Over a zero section `z ⟶ x` of `T ⊕ N[n + 2]`, a point of the fibre over `x` which projects
to a point over `z` is in the component of the section of that point. -/
def InjectiveAtZeroSections (f : P ⟶ Q) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ)
    {x z : Q.left _⦋0⦌} (d : SSet.Edge x z) (i : SSet.Edge z x)
    (ed : SSet.Edge (resolvedPoint (squareZeroShift k T N ((n : ℤ) + 2)))
      (resolvedPoint (DGQuotient.commQuotient
        (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann)))
    (ei : SSet.Edge
      (resolvedPoint (DGQuotient.commQuotient (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann))
      (resolvedPoint (squareZeroShift k T N ((n : ℤ) + 2)))),
    Q.hom.app _ d.edge = ed.edge →
    edgeClass ed = resolvedClass
      (DGQuotient.commQuotientMap (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann) →
    Q.hom.app _ i.edge = ei.edge →
    edgeClass ei = resolvedClass (splitSection k T N ((n : ℤ) + 2)) →
    edgeClass i ≫ edgeClass d = 𝟙 _ →
    ∀ (t : (pointFibre f z) _⦋0⦌) (y y₀ : (pointFibre f x) _⦋0⦌),
      Transports (W := Over.mk f.left) (edgeClass i) t y₀ →
      Transports (W := Over.mk f.left) (edgeClass d) y t → SSet.π₀.mk y = SSet.π₀.mk y₀

variable {A : CommDGAlgCat.{u} k}

/-- The class of an isomorphism is invertible. -/
theorem isIso_underClass_of_isIso (σ : Over.mk (underDiagram A) ⟶ Q) {U V : Under A} (φ : U ⟶ V)
    [IsIso φ] : IsIso (underClass σ φ) :=
  ⟨underClass σ (inv φ), by rw [← underClass_comp, IsIso.hom_inv_id, underClass_id],
    by rw [← underClass_comp, IsIso.inv_hom_id, underClass_id]⟩

/-- The class of a map with invertible resolved class is invertible. -/
theorem isIso_underClass (hQ : leftFibrations Q.hom) (σ : Over.mk (underDiagram A) ⟶ Q)
    {U V : Under A} (φ : U ⟶ V)
    (h : ∃ r, resolvedClass φ.right ≫ r = 𝟙 _ ∧ r ≫ resolvedClass φ.right = 𝟙 _) :
    IsIso (underClass σ φ) := by
  have := animatedAlgebras.quasicategory k
  have := hQ.innerFibration
  have : SSet.Quasicategory Q.left := SSet.quasicategory_of_innerFibration Q.hom
  obtain ⟨e, he, hc⟩ := map_underSection_map σ φ
  have hi : (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge e.edge :=
    (SSet.isInvertibleEdge_iff_isIso_homMk e).2 ((congrArg IsIso hc).mpr ⟨h⟩)
  exact (SSet.isInvertibleEdge_iff_isIso_homMk ((underEdge φ).map σ.left)).1
    (hQ.isInvertibleEdge_of_map (Eq.substr (p := (animatedAlgebras k).IsInvertibleEdge) he hi))

section Extension

variable {f : P ⟶ Q} {J : Type} [SmallCategory J] {D : J ⥤ CommDGAlgCat.{u} k}

/-- The values on the shape of the section restricted to a cone. -/
theorem app_shapeIncl_coneUnderSection (σ : Over.mk (underDiagram A) ⟶ Q) (c : Cone D)
    (a : A ⟶ c.pt) (j : J) :
    (nerveMap (shapeIncl.{u} J) ≫ (coneUnderSection σ c a).left).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (AsSmall.up.obj j)) = underPoint σ (coneUnderObj c a j) :=
  (congrArg (fun v => (coneUnderSection σ c a).left.app _ v) (nerveMap_app_mk₀ _ _)).trans
    (coneUnderSection_app σ c a (WithInitial.of j))

/-- The values on arrows of the shape of the section restricted to a cone. -/
theorem app_shapeIncl_coneUnderSection_edge (σ : Over.mk (underDiagram A) ⟶ Q) (c : Cone D)
    (a : A ⟶ c.pt) {i j : J} (φ : i ⟶ j) :
    (nerveMap (shapeIncl.{u} J) ≫ (coneUnderSection σ c a).left).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map φ)) =
        ((underEdge (coneUnderMap c a φ)).map σ.left).edge :=
  (congrArg (fun v => (coneUnderSection σ c a).left.app _ v)
    (CategoryTheory.nerveMap_app_mk₁ _ _)).trans
    (coneUnderSection_app_edge σ c a (WithInitial.incl.map φ))

/-- **Extension to the apex.** Compatible points over a diagram come from a point over the apex
of a cone along which both fibrations are local. -/
theorem exists_transports_apex (hP : leftFibrations P.hom) (hQ : leftFibrations Q.hom)
    (hf : leftFibrations f.left) (σ : Over.mk (underDiagram A) ⟶ Q) (c : Cone D) (a : A ⟶ c.pt)
    (hcP : SSet.IsLocalAlong (coneInclusion c) P) (hcQ : SSet.IsLocalAlong (coneInclusion c) Q)
    (τ : nerve (AsSmall.{u + 1} J) ⟶ P.left)
    (hτ : τ ≫ f.left = nerveMap (shapeIncl.{u} J) ≫ (coneUnderSection σ c a).left) :
    ∃ x : (pointFibre f (underPoint σ (coneUnderApex c a))) _⦋0⦌,
      ∀ (j : J) (y : (pointFibre f (underPoint σ (coneUnderObj c a j))) _⦋0⦌),
        fibreImage y = τ.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj j)) →
          Transports (W := Over.mk f.left) (underClass σ (coneUnderLeg c a j)) x y := by
  have := animatedAlgebras.quasicategory k
  have := hQ.innerFibration
  have : SSet.Quasicategory Q.left := SSet.quasicategory_of_innerFibration Q.hom
  obtain ⟨τ', hτ', hε⟩ :=
    SSet.IsLocalAlong.exists_lift_extension hQ hP f hf hcQ hcP (coneUnderSection σ c a) τ hτ
  have hv : ∀ x : WithInitial J,
      f.left.app _ (τ'.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj x))) =
        underPoint σ ((coneUnder c a).obj x) := fun x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hτ' (op ⦋0⦌)) _ :).trans
      (coneUnderSection_app σ c a x)
  obtain ⟨x, hx⟩ := exists_fibre_point (W := Over.mk f.left) _ (hv WithInitial.star)
  refine ⟨x, fun j y hy => ?_⟩
  obtain ⟨z, hz⟩ := exists_fibre_point (W := Over.mk f.left) _ (hv (WithInitial.of j))
  let φ := (AsSmall.up : WithInitial J ⥤ AsSmall.{u + 1} (WithInitial J)).map
    (WithInitial.starInitial.to (WithInitial.of j))
  have h₁ : Transports (W := Over.mk f.left) (underClass σ (coneUnderLeg c a j)) x z :=
    Transports.of_edge _ (((nerve.edgeMk φ).map τ').ofEq hx.symm hz.symm)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hτ' (op ⦋1⦌)) _ :).trans
        (coneUnderSection_app_edge σ c a _))
  obtain ⟨ε, hε'⟩ := hε (ComposableArrows.mk₀ (AsSmall.up.obj j))
  have hg : (coneInclusion c).left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj j)) =
      ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of j)) :=
    nerveMap_app_mk₀ _ _
  have hid : Transports (W := Over.mk f.left)
      (𝟙 (hoObj (underPoint σ (coneUnderObj c a j)))) z y := by
    have h := Transports.of_edge (W := Over.mk f.left) (x := z) (y := y)
      (SSet.Edge.id (underPoint σ (coneUnderObj c a j)))
      (ε.ofEq ((congrArg (τ'.app _) hg).trans hz.symm) hy.symm) (hε'.trans ?_)
    · rwa [show edgeClass (SSet.Edge.id (underPoint σ (coneUnderObj c a j))) = 𝟙 _ from
        HomotopyCategory.homMk_id _] at h
    · rw [SSet.Edge.id_edge, SSet.Edge.id_edge]
      exact congrArg (Q.left.σ 0) (app_shapeIncl_coneUnderSection σ c a j)
  have h := h₁.trans hf hid
  rwa [Category.comp_id] at h

end Extension

variable {f : P ⟶ Q}

/-- The two quotients of the cover of a square have an invertible class. -/
theorem exists_inv_resolvedClass_toQuot_postnikovForget (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) :
    ∃ r, resolvedClass ((postnikovSquareZero hA n).toQuot ≫ postnikovForget hA n) ≫ r = 𝟙 _ ∧
      r ≫ resolvedClass ((postnikovSquareZero hA n).toQuot ≫ postnikovForget hA n) = 𝟙 _ := by
  have hquot : ∀ i < 0,
      (DGQuotient.commQuotient (postnikovSquareZero hA n).isDGIdeal_ker).obj.deg i = ⊥ :=
    fun i hi => (Submodule.eq_bot_iff _).2 fun q hq => by
      obtain ⟨y, hy, rfl⟩ := DGQuotient.exists_commQuotientMap_eq hq
      rw [eq_zero_of_connective (postnikov_connective hA (n + 1)) hi hy, map_zero]
  obtain ⟨u, hu₁, hu₂⟩ := exists_inv_resolvedClass
    ((postnikovSquareZero hA n).cover_connective (postnikov_connective hA (n + 1))) hquot
    (postnikovSquareZero hA n).toQuot (postnikovSquareZero hA n).toQuot_surjective
    fun a ha hda => (postnikovSquareZero hA n).exists_toQuot_primitive' ha hda
  obtain ⟨v, hv₁, hv₂⟩ := exists_inv_resolvedClass hquot (postnikov_connective hA n)
    (postnikovForget hA n) (postnikovForget_surjective hA n)
    fun a ha hda => exists_postnikovForget_primitive' hA ha hda
  refine ⟨v ≫ u, ?_, ?_⟩
  · rw [resolvedClass_comp, Category.assoc, reassoc_of% hv₁, hu₁]
  · rw [resolvedClass_comp, Category.assoc, reassoc_of% hu₂, hv₂]

/-- **Injectivity at the bases of the tower.** Over the base of a square, a point projecting to one
over its discrete corner is in the component of the zero section of that point. -/
theorem π₀_mk_eq_of_baseRetraction (hQ : leftFibrations Q.hom) (hf : leftFibrations f.left)
    (H : InjectiveAtZeroSections f) (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ)
    (σ : Over.mk (underDiagram A) ⟶ Q)
    {aR : A ⟶ DGQuotient.commQuotient (postnikovSquareZero hA n).isDGIdeal_ann}
    {aB : A ⟶ (postnikovSquareZero hA n).base} (r : Under.mk aR ⟶ Under.mk aB)
    (ret : Under.mk aB ⟶ Under.mk aR) (hr : r.right = (postnikovSquareZero hA n).bottom)
    (hret : ret.right = (postnikovSquareZero hA n).baseRetraction)
    {u : (pointFibre f (underPoint σ (Under.mk aR))) _⦋0⦌}
    {b b₀ : (pointFibre f (underPoint σ (Under.mk aB))) _⦋0⦌}
    (hb₀ : Transports (W := Over.mk f.left) (underClass σ r) u b₀)
    (hb : Transports (W := Over.mk f.left) (underClass σ ret) b u) :
    SSet.π₀.mk b = SSet.π₀.mk b₀ := by
  have := animatedAlgebras.quasicategory k
  have := hQ.innerFibration
  have : SSet.Quasicategory Q.left := SSet.quasicategory_of_innerFibration Q.hom
  obtain ⟨T, _, _, N, _, _, _, _, _, _, g, j, hsec, hproj⟩ := exists_splitModel_base hA n
  let eX : Under.mk aB ≅ Under.mk (aB ≫ g.inv) := Under.isoMk g.symm rfl
  let eZ : Under.mk aR ≅ Under.mk (aR ≫ j.inv) := Under.isoMk j.symm rfl
  let dU : Under.mk (aB ≫ g.inv) ⟶ Under.mk (aR ≫ j.inv) := eX.inv ≫ ret ≫ eZ.hom
  let iU : Under.mk (aR ≫ j.inv) ⟶ Under.mk (aB ≫ g.inv) := eZ.inv ≫ r ≫ eX.hom
  have hr' : r ≫ ret = 𝟙 _ := Under.UnderMorphism.ext ((congrArg₂ (· ≫ ·) hr hret).trans
    (postnikovSquareZero hA n).bottom_baseRetraction)
  have hdi : iU ≫ dU = 𝟙 _ := by
    simp only [iU, dU, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hr', Iso.inv_hom_id]
  have hdU : dU.right = DGQuotient.commQuotientMap
      (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann :=
    (congrArg (fun v => g.hom ≫ v ≫ j.inv) hret).trans hproj.symm
  have hiU : iU.right = splitSection k T N ((n : ℤ) + 2) :=
    (congrArg (fun v => j.hom ≫ v ≫ g.inv) hr).trans hsec.symm
  obtain ⟨y, hy⟩ := Transports.exists_right (W := Over.mk f.left) hf (underClass σ eX.hom) b
  obtain ⟨y₀, hy₀⟩ := Transports.exists_right (W := Over.mk f.left) hf (underClass σ eX.hom) b₀
  obtain ⟨t, ht⟩ := Transports.exists_right (W := Over.mk f.left) hf (underClass σ eZ.hom) u
  obtain ⟨ed, hed, hedc⟩ := map_underSection_map σ dU
  obtain ⟨ei, hei, heic⟩ := map_underSection_map σ iU
  have hti : Transports (W := Over.mk f.left) (underClass σ iU) t y₀ :=
    ht.div' hf (hb₀.trans hf hy₀) (by
      rw [← underClass_comp, ← underClass_comp]
      exact congrArg (underClass σ) (Iso.hom_inv_id_assoc _ _))
  have hyd : Transports (W := Over.mk f.left) (underClass σ dU) y t :=
    hy.div' hf (hb.trans hf ht) (by
      rw [← underClass_comp, ← underClass_comp]
      exact congrArg (underClass σ) (Iso.hom_inv_id_assoc _ _))
  have key := H T N n ((underEdge dU).map σ.left) ((underEdge iU).map σ.left) ed ei hed
    (hedc.trans (congrArg resolvedClass hdU)) hei (heic.trans (congrArg resolvedClass hiU))
    ((underClass_comp σ iU dU).symm.trans ((congrArg (underClass σ) hdi).trans
      (underClass_id σ _))) t y y₀ hti hyd
  have hi : underClass σ eX.hom ≫ underClass σ eX.inv = 𝟙 _ := by
    rw [← underClass_comp, Iso.hom_inv_id, underClass_id]
  exact (hy.inv hf hi).π₀_mk_eq hf ((hy₀.inv hf hi).congr hf key.symm rfl)

/-- **Extension over a cospan.** Points over the feet of a cospan with one transport to its end
come from a point over the apex of a cone along which both fibrations are local. -/
theorem exists_transports_of_cospan (hP : leftFibrations P.hom) (hQ : leftFibrations Q.hom)
    (hf : leftFibrations f.left) (σ : Over.mk (underDiagram A) ⟶ Q)
    {D : WalkingCospan ⥤ CommDGAlgCat.{u} k} (c : Cone D) (a : A ⟶ c.pt)
    (hcP : SSet.IsLocalAlong (coneInclusion c) P) (hcQ : SSet.IsLocalAlong (coneInclusion c) Q)
    {yl : (pointFibre f (underPoint σ (coneUnderObj c a WalkingCospan.left))) _⦋0⦌}
    {yr : (pointFibre f (underPoint σ (coneUnderObj c a WalkingCospan.right))) _⦋0⦌}
    {b : (pointFibre f (underPoint σ (coneUnderObj c a WalkingCospan.one))) _⦋0⦌}
    (hl : Transports (W := Over.mk f.left)
      (underClass σ (coneUnderMap c a WalkingCospan.Hom.inl)) yl b)
    (hr : Transports (W := Over.mk f.left)
      (underClass σ (coneUnderMap c a WalkingCospan.Hom.inr)) yr b) :
    ∃ x : (pointFibre f (underPoint σ (coneUnderApex c a))) _⦋0⦌,
      Transports (W := Over.mk f.left)
        (underClass σ (coneUnderLeg c a WalkingCospan.left)) x yl := by
  have := animatedAlgebras.quasicategory k
  have := hQ.innerFibration
  have : SSet.Quasicategory Q.left := SSet.quasicategory_of_innerFibration Q.hom
  obtain ⟨δl, hδl⟩ := (transports_id_self yl).div hf hl
    ((underEdge (coneUnderMap c a WalkingCospan.Hom.inl)).map σ.left) (Category.id_comp _)
  obtain ⟨δr, hδr⟩ := (transports_id_self yr).div hf hr
    ((underEdge (coneUnderMap c a WalkingCospan.Hom.inr)).map σ.left) (Category.id_comp _)
  obtain ⟨τ, hτ, hτl, -⟩ := exists_lift_cospan f.left
    (nerveMap (shapeIncl.{u} WalkingCospan) ≫ (coneUnderSection σ c a).left)
    δl.edge δr.edge (hδl.trans (app_shapeIncl_coneUnderSection_edge σ c a _).symm)
    (hδr.trans (app_shapeIncl_coneUnderSection_edge σ c a _).symm)
    (δl.tgt_eq.trans δr.tgt_eq.symm)
  obtain ⟨x, hx⟩ := exists_transports_apex hP hQ hf σ c a hcP hcQ τ hτ
  refine ⟨x, hx _ yl ?_⟩
  refine δl.src_eq.symm.trans ((congrArg (P.left.δ 1) hτl.symm).trans
    ((SSet.δ_naturality_apply τ 1 _).symm.trans ?_))
  exact congrArg (τ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- **One step of the tower.** Points over a stage compatible with one over the stage `0` come
from the next stage. -/
theorem exists_transports_step (hP : leftFibrations P.hom) (hQ : leftFibrations Q.hom)
    (hf : leftFibrations f.left) (H : InjectiveAtZeroSections f) (hA : ∀ i < 0, A.obj.deg i = ⊥)
    (n : ℕ) (hcP : SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) P)
    (hcQ : SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) Q)
    (σ : Over.mk (underDiagram A) ⟶ Q) {a₁ : A ⟶ postnikov hA (n + 1)} {aₙ : A ⟶ postnikov hA n}
    {a₀ : A ⟶ postnikov hA 0} (φ : Under.mk a₁ ⟶ Under.mk aₙ) (hφ : φ.right = postnikovStep hA n)
    (θ : Under.mk aₙ ⟶ Under.mk a₀)
    (hθ : postnikovMap hA n ≫ θ.right = postnikovMap hA 0)
    {p₀ : (pointFibre f (underPoint σ (Under.mk a₀))) _⦋0⦌}
    {x : (pointFibre f (underPoint σ (Under.mk aₙ))) _⦋0⦌}
    (hx : Transports (W := Over.mk f.left) (underClass σ θ) x p₀) :
    ∃ x', Transports (W := Over.mk f.left) (underClass σ φ) x' x := by
  have := animatedAlgebras.quasicategory k
  have := hQ.innerFibration
  have : SSet.Quasicategory Q.left := SSet.quasicategory_of_innerFibration Q.hom
  let S := postnikovSquareZero hA n
  let C := coneUnderObj S.squareCone a₁ WalkingCospan.left
  let B := coneUnderObj S.squareCone a₁ WalkingCospan.one
  let R := coneUnderObj S.squareCone a₁ WalkingCospan.right
  let l : C ⟶ B := coneUnderMap S.squareCone a₁ WalkingCospan.Hom.inl
  let r : R ⟶ B := coneUnderMap S.squareCone a₁ WalkingCospan.Hom.inr
  have hw : a₁ ≫ postnikovStep hA n = aₙ := by rw [← hφ]; exact Under.w φ
  have hπ : postnikovMap hA (n + 1) ≫ postnikovStep hA n ≫ θ.right = postnikovMap hA 0 := by
    rw [← Category.assoc, postnikovMap_step, hθ]
  obtain ⟨ψ, hψ, hψb⟩ := exists_quotientToZero hA _ hπ
  have hC : C.hom = a₁ ≫ S.incl := rfl
  have hR : R.hom = a₁ ≫ DGQuotient.commQuotientMap S.isDGIdeal_ann := rfl
  let fgt : C ⟶ Under.mk aₙ := Under.homMk (S.toQuot ≫ postnikovForget hA n)
    ((congrArg (· ≫ _) hC).trans ((Category.assoc _ _ _).trans ((congrArg (a₁ ≫ ·)
      ((S.incl_toQuot_assoc _).trans (commQuotientMap_postnikovForget hA n))).trans hw)))
  let ψU : R ⟶ Under.mk a₀ := Under.homMk ψ
    ((congrArg (· ≫ ψ) hR).trans ((Category.assoc _ _ _).trans ((congrArg (a₁ ≫ ·) hψ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.right) hw).trans (Under.w θ))))))
  let retU : B ⟶ R := Under.homMk S.baseRetraction (by
    exact (congrArg (· ≫ _) (Under.w r).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (R.hom ≫ ·) S.bottom_baseRetraction).trans (Category.comp_id _))))
  have hfgt : IsIso (underClass σ fgt) :=
    isIso_underClass hQ σ fgt (exists_inv_resolvedClass_toQuot_postnikovForget hA n)
  have hψU : IsIso ψU := by
    have hi : IsIso ψ := isIso_of_bijective_toAlgHom ψ hψb
    exact (Under.isoMk (f := R) (g := Under.mk a₀) (@asIso _ _ _ _ ψ hi) (Under.w ψU)).isIso_hom
  have hψσ : IsIso (underClass σ ψU) := isIso_underClass_of_isIso σ ψU
  obtain ⟨yC, hyC⟩ := Transports.exists_left (W := Over.mk f.left) hf
    (IsIso.inv_hom_id (underClass σ fgt)) x
  obtain ⟨yR, hyR⟩ := Transports.exists_left (W := Over.mk f.left) hf
    (IsIso.inv_hom_id (underClass σ ψU)) p₀
  obtain ⟨b, hb⟩ := Transports.exists_right (W := Over.mk f.left) hf (underClass σ l) yC
  obtain ⟨b₀, hb₀⟩ := Transports.exists_right (W := Over.mk f.left) hf (underClass σ r) yR
  have hbR : Transports (W := Over.mk f.left) (underClass σ retU) b yR := by
    have he : fgt ≫ θ = l ≫ retU ≫ ψU :=
      Under.UnderMorphism.ext ((Category.assoc _ _ _).trans
        (toQuot_postnikovForget_truncation hA θ.right _ rfl ψ hψ))
    have h := hyC.trans hf hx
    rw [← underClass_comp, he, underClass_comp] at h
    have h' := (hb.div' hf h rfl).trans hf (hyR.inv hf (IsIso.hom_inv_id _))
    rwa [underClass_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h'
  -- the points over the base agree, by the hypothesis at the split model
  have hbb : SSet.π₀.mk b = SSet.π₀.mk b₀ :=
    π₀_mk_eq_of_baseRetraction hQ hf H hA n σ (aR := R.hom) (aB := B.hom) r retU rfl rfl hb₀ hbR
  -- the cospan of points and its extension
  obtain ⟨x₁, hx₁⟩ := exists_transports_of_cospan hP hQ hf σ S.squareCone a₁ hcP hcQ hb
    (hb₀.congr hf rfl hbb.symm)
  let i := coneUnderApexIso S.squareCone a₁
  obtain ⟨x', hx'⟩ := Transports.exists_left (W := Over.mk f.left) hf
    (b := underClass σ i.inv) (a := underClass σ i.hom)
    (by rw [← underClass_comp, Iso.inv_hom_id, underClass_id]) x₁
  refine ⟨x', ?_⟩
  have h := hx'.trans hf (hx₁.trans hf hyC)
  rw [← underClass_comp, ← underClass_comp] at h
  have hi : φ = i.hom ≫ coneUnderLeg S.squareCone a₁ WalkingCospan.left ≫ fgt :=
    Under.UnderMorphism.ext ((hφ.trans ((S.incl_toQuot_assoc _).trans
      (commQuotientMap_postnikovForget hA n)).symm).trans (Category.id_comp _).symm)
  rwa [hi]

/-- **Lifting along the Postnikov tower.** Over a semifree connective algebra a point over the
stage `0` comes from a point over the algebra. -/
theorem exists_transports_postnikovMap (hP : leftFibrations P.hom) (hQ : leftFibrations Q.hom)
    (hf : leftFibrations f.left) (hlP : IsPostnikovLocal P) (hlQ : IsPostnikovLocal Q)
    (H : InjectiveAtZeroSections f) {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥)
    (hsA : IsSemifree A) {q q₀ : Q.left _⦋0⦌}
    (ε : SSet.Edge q q₀) (e : SSet.Edge (resolvedPoint A) (resolvedPoint (postnikov hA 0)))
    (hε : Q.hom.app _ ε.edge = e.edge) (he : edgeClass e = resolvedClass (postnikovMap hA 0))
    (p₀ : (pointFibre f q₀) _⦋0⦌) :
    ∃ p : (pointFibre f q) _⦋0⦌, Transports (W := Over.mk f.left) (edgeClass ε) p p₀ := by
  have := animatedAlgebras.quasicategory k
  have := hQ.innerFibration
  have : SSet.Quasicategory Q.left := SSet.quasicategory_of_innerFibration Q.hom
  obtain ⟨σ, hσ⟩ := exists_underSection hQ q ((congrArg (Q.hom.app _) ε.src_eq.symm).trans
    ((SSet.δ_naturality_apply Q.hom 1 ε.edge).trans
      ((congrArg (SimplicialObject.δ (animatedAlgebras k : SSet.{u + 1}) 1) hε).trans e.src_eq)))
  let c := postnikovCone hA
  have hap : Under.mk (𝟙 A) = coneUnderApex c (𝟙 A) :=
    congrArg Under.mk ((Category.id_comp _).trans ((congrArg (coneFunctor c).map
      (WithInitial.starInitial.hom_ext _ (𝟙 _))).trans ((coneFunctor c).map_id _))).symm
  rw [hap] at hσ
  subst hσ
  let S : ℕ → Under A := fun n => coneUnderObj c (𝟙 A) (op n)
  let toZero : ∀ n, S n ⟶ S 0 := fun n => coneUnderMap c (𝟙 A) (homOfLE (Nat.zero_le n)).op
  let step : ∀ n, S (n + 1) ⟶ S n := fun n =>
    coneUnderMap c (𝟙 A) (homOfLE (Nat.le_succ n)).op
  have hstep : ∀ n, step n ≫ toZero n = toZero (n + 1) := fun n =>
    ((coneUnder c (𝟙 A)).map_comp _ _).symm.trans (congrArg (coneUnder c (𝟙 A)).map
      ((WithInitial.incl.map_comp _ _).symm.trans
        (congrArg WithInitial.incl.map (Subsingleton.elim _ _))))
  have hzero : toZero 0 = 𝟙 _ :=
    ((congrArg (fun φ => coneUnderMap c (𝟙 A) φ) (Subsingleton.elim _ (𝟙 _))).trans
      ((coneUnder c (𝟙 A)).map_id _))
  -- the given point over the stage zero, moved to that of the section
  obtain ⟨e', he', hec⟩ := map_underSection_map σ (coneUnderLeg c (𝟙 A) (op 0))
  obtain ⟨c₀, hc₀, hεc⟩ := hQ.exists_isIso_factor ε
    ((underEdge (coneUnderLeg c (𝟙 A) (op 0))).map σ.left) e e' hε he' (he.trans hec.symm)
  obtain ⟨p₁, hp₁⟩ := Transports.exists_right (W := Over.mk f.left) hf c₀ p₀
  let y := nerveMap (shapeIncl.{u} ℕᵒᵖ) ≫ (coneUnderSection σ c (𝟙 A)).left
  have hy : ∀ n, y.app _ (TowerSections.vertex n) = underPoint σ (S n) := fun n =>
    app_shapeIncl_coneUnderSection σ c (𝟙 A) (op n)
  have hye : ∀ n, y.app _ (TowerSections.edge n) = ((underEdge (step n)).map σ.left).edge :=
    fun n => app_shapeIncl_coneUnderSection_edge σ c (𝟙 A) _
  obtain ⟨τ, hτ, hτP⟩ := TowerSections.exists_lift_of_mem hf y
    (fun n => {z | ∃ x : (pointFibre f (underPoint σ (S n))) _⦋0⦌, fibreImage x = z ∧
      Transports (W := Over.mk f.left) (underClass σ (toZero n)) x p₁})
    ⟨fibreImage p₁, ⟨p₁, rfl, by
      rw [hzero, underClass_id]; exact transports_id_self p₁⟩,
      (hom_app_fst (W := Over.mk f.left) p₁).trans (hy 0).symm⟩
    (fun m d hd ⟨x, hxd, hx⟩ => by
      have hd' := hd.trans (hye m)
      obtain ⟨x', hx'⟩ := exists_fibre_point (W := Over.mk f.left) (P.left.δ 1 d)
        ((SSet.δ_naturality_apply f.left 1 d).trans
          ((congrArg (Q.left.δ 1) hd').trans ((underEdge (step m)).map σ.left).src_eq))
      refine ⟨x', hx', ?_⟩
      have h := (Transports.of_edge (W := Over.mk f.left) (x := x') (y := x) _
        (SSet.Edge.mk d hx'.symm hxd.symm) hd').trans hf hx
      rwa [← underClass_eq, ← underClass_comp, hstep] at h)
    fun m z ⟨x, hxz, hx⟩ _ => by
      obtain ⟨x', hx'⟩ := exists_transports_step hP hQ hf H hA m
        ((hlP.tower A hA hsA).2 m) ((hlQ.tower A hA hsA).2 m) σ
        (a₁ := (S (m + 1)).hom) (aₙ := (S m).hom) (a₀ := (S 0).hom) (step m)
        (Functor.ofOpSequence_map_homOfLE_succ _ m) (toZero m)
        (by
          have h := congrArg (·.right) (Under.UnderMorphism.ext (f := coneUnderLeg c (𝟙 A) (op m)
            ≫ toZero m) (g := coneUnderLeg c (𝟙 A) (op 0)) ((postnikovCone hA).w _))
          exact h) hx
      obtain ⟨δ, hδ⟩ := (transports_id_self x').div hf hx' ((underEdge (step m)).map σ.left)
        (Category.id_comp _)
      exact ⟨δ.edge, δ.tgt_eq.trans hxz, hδ.trans (hye m).symm⟩
  obtain ⟨x, hx⟩ := exists_transports_apex hP hQ hf σ c (𝟙 A)
    (hlP.tower A hA hsA).1 (hlQ.tower A hA hsA).1 τ hτ
  obtain ⟨x₀, hx₀, hx₀p⟩ := hτP 0
  rw [hzero, underClass_id] at hx₀p
  refine ⟨x, ?_⟩
  have h := ((hx (op 0) x₀ hx₀).trans hf hx₀p).trans hf (hp₁.inv hf (IsIso.hom_inv_id c₀))
  rw [Category.comp_id, underClass_eq, ← hεc] at h
  exact ((Category.assoc _ _ _).trans ((congrArg (edgeClass ε ≫ ·) (IsIso.hom_inv_id c₀)).trans
    (Category.comp_id _))) ▸ h

end DerivedGeometry

end
