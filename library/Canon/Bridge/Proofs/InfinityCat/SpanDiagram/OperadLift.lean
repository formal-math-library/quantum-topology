import Canon.Bridge.Proofs.InfinityCat.PrLTensor.OperatorArrows
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.InertUniversal
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.KernelEdges
import Canon.Lemmas.InfinityCat.SpanDiagram.InertEdges
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionsRestrictionHom

/-!
# Correspondences of tuples act on presentable infinity-categories

Let `F` be a functor on tuples whose value at a tuple is, through the inert maps, the product of
presentable infinity-categories at the entries, which sends maps of tuples to functors that
preserve colimits separately and whose backward legs have such right adjoints.  Then the
correspondences of tuples map to the operad of presentable infinity-categories over pointed
finite sets: a correspondence goes to pulling forward followed by pushing backward, and pure
projections go to coCartesian edges.

See more: Gaitsgory–Rozenblyum, volume I, Chapter 7 (correspondences).

## Main results

* `InfinityCat.SpanShape.eq_mk₁_of_legs`: the chain of a correspondence from its legs.
* `InfinityCat.spanDiagramsOver.exists_operadLift`: the map to the operad.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- Identity arrows of an isomorphism with terminal arrows are terminal. -/
theorem isTerminalArrow_of_isIso {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (f : C ⟶ D)
    [IsIso f] (hex : HasTerminalArrows f) (d : D _⦋0⦌) :
    IsTerminalArrow f ((inv f).app _ d) (D.σ 0 d) := by
  have hd : f.app _ ((inv f).app _ d) = d :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id f) (op ⦋0⦌)) d
  let α : Edge (f.app _ ((inv f).app _ d)) d := (Edge.id d).ofEq hd.symm rfl
  have hα : IsHomUniversal f α := fun x => by
    have : IsIso (SSet.Truncated.HomotopyCategory.homMk α.toTruncated) :=
      (SSet.isInvertibleEdge_iff_isIso_homMk α).1 ((isInvertibleEdge_iff_edge α).1
        (show IsInvertibleEdge α from
          isInvertibleEdge_of_edge_eq (f := Edge.id d) rfl (isInvertibleEdge_id d)))
    exact (asIso (SSet.Truncated.HomotopyCategory.homMk α.toTruncated)).homToEquiv.bijective.comp
      ((isEquivalence_of_isIso f).bijective_map x _)
  exact hα.isTerminalArrow_of_hasTerminalArrows hex

/-- A chain read off from the legs of one correspondence. -/
theorem SpanShape.eq_mk₁_of_legs {B : Type (u + 1)} [Category.{0} B]
    {Q : SpanShape.{u} 1 ⥤ B} {a : ComposableArrows B 1}
    (h : Q = SpanShape.lastFunctor 1 ⋙ a) {g : Q.obj SpanShape.span ⟶ Q.obj (SpanShape.point 1)}
    (hg : Q.map (homOfLE SpanShape.point_one_le_span) ≫ g = 𝟙 _) :
    a = ComposableArrows.mk₁ (Q.map (homOfLE SpanShape.firstPoint_le_span) ≫ g) := by
  subst h
  obtain rfl : g = 𝟙 (a.obj 1) := by
    refine Eq.trans ?_ hg
    exact ((congrArg (· ≫ g) (a.map_id 1)).trans (Category.id_comp g)).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  change a.hom = eqToHom rfl ≫ (a.map _ ≫ 𝟙 _) ≫ eqToHom rfl
  simp
  rfl

namespace spanDiagramsOver

open PointedTuple SpanDescent

variable {C : Type (u + 1)} [Category.{u} C] {F : PointedTuple C ⥤ SSet.{u}}

/-- **Correspondences of tuples map to the operad of presentable infinity-categories.** -/
theorem exists_operadLift (hF : ∀ X, Quasicategory (F.obj X)) (V : C → PresentableObj.{w, u})
    (ev : ∀ Y : C, F.obj ((constant 1).obj (op Y)) ⟶ (V Y).carrier)
    (hev : ∀ Y, IsEquivalence (ev Y))
    (hψ : ∀ X : PointedTuple C,
      IsEquivalence (piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)))
    (hmul : ∀ {X Y : PointedTuple C} (f : X ⟶ Y),
      ∃ o : PresentableFamily.toCatFamily ⟨X.index.card, fun i => V (X.obj i)⟩ ⟶
          PresentableFamily.toCatFamily ⟨Y.index.card, fun j => V (Y.obj j)⟩,
        PresentableFamily.IsMultilinear.{w} o ∧ CatFamily.index o = f.index ∧
          AreNaturallyEquivalent (F.map f ≫ piSSetLift fun j => F.map (Y.inert j) ≫ ev (Y.obj j))
            ((piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)) ≫ CatFamily.productHom o))
    (hpush : ∀ {X Y : PointedTuple C} (b : X ⟶ Y), IsIso (toFinPtd.map b) →
      HasTerminalArrows (F.map b) →
      ∃ (G : F.obj Y ⟶ F.obj X) (ε : F.obj Y ⊗ Δ[1] ⟶ F.obj Y)
        (o : PresentableFamily.toCatFamily ⟨Y.index.card, fun j => V (Y.obj j)⟩ ⟶
          PresentableFamily.toCatFamily ⟨X.index.card, fun i => V (X.obj i)⟩),
        ι₀ ≫ ε = G ≫ F.map b ∧ ι₁ ≫ ε = 𝟙 _ ∧
          (∀ d, IsTerminalArrow (F.map b) (G.app _ d) (homotopyTrace ε d)) ∧
          PresentableFamily.IsMultilinear.{w} o ∧
          (∀ i, (b.index i).bind (CatFamily.index o) = some i) ∧
          AreNaturallyEquivalent (G ≫ piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i))
            ((piSSetLift fun j => F.map (Y.inert j) ≫ ev (Y.obj j)) ≫ CatFamily.productHom o)) :
    ∃ (Φ₀ : spanDiagramsOver F toFinPtd ⟶ CatInfty.{u})
      (Φ : spanDiagramsOver F toFinPtd ⟶ PrLTensor.{w, u}),
      NatEquiv (firstVertex _ ≫ Φ₀)
        (diagram (sectionsFunctor F toFinPtd)
          fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _) ∧
      Φ ≫ PrLTensor.proj = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}) ∧
      (∀ x, Φ.app (op ⦋0⦌) x =
        PrLTensor.object (fun i => V ((x.1.1.1.obj SpanShape.firstPoint).obj i))) ∧
      AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀ ∧
      ∀ e : (spanDiagramsOver F toFinPtd) _⦋1⦌,
        NFin.IsInertEdge
          ((proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e) →
        (∀ {x y : SpanShape.{u} 1} (h : x ≤ y), x.last = y.last →
          IsIso (e.1.1.1.map (homOfLE h))) →
        (∀ {x y : SpanShape.{u} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
          (j : Fin (e.1.1.1.obj y).index.card)
          (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
          IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
        IsCoCartesianEdge PrLTensor.proj.{w, u} (Φ.app _ e) := by
  let K := spanDiagramsOver F (toFinPtd (C := C))
  obtain ⟨Φ₀, hΦ₀⟩ := exists_spanFunctor (P := toFinPtd (C := C)) hF
  obtain ⟨c, hc, hedge⟩ := exists_spanFunctor_pushPull hF hΦ₀
  have hval : ∀ (e : K _⦋1⦌)
      (G : F.obj (e.1.1.1.obj SpanShape.span) ⟶ F.obj (e.1.1.1.obj (SpanShape.point 1)))
      (ε : F.obj (e.1.1.1.obj SpanShape.span) ⊗ Δ[1] ⟶ F.obj (e.1.1.1.obj SpanShape.span)),
      ι₀ ≫ ε = G ≫ F.map (e.1.1.1.map (homOfLE SpanShape.point_one_le_span)) → ι₁ ≫ ε = 𝟙 _ →
      (∀ d, IsTerminalArrow (F.map (e.1.1.1.map (homOfLE SpanShape.point_one_le_span)))
        (G.app _ d) (homotopyTrace ε d)) →
      AreNaturallyEquivalent ((CatInfty.functor ((Edge.mk' e).map Φ₀)).hom ≫ c _)
        (c _ ≫ (show F.obj ((K.δ 1 e).1.1.1.obj SpanShape.firstPoint) ⟶
            F.obj ((K.δ 0 e).1.1.1.obj SpanShape.firstPoint) from
          F.map (e.1.1.1.map (homOfLE SpanShape.firstPoint_le_span)) ≫ G)) := fun e G ε h₀ h₁ hε =>
    (congrArg (fun z => AreNaturallyEquivalent _ (c _ ≫ z))
      (congrArg₂ (· ≫ ·) (congrArg F.map (Category.id_comp _))
        ((congrArg (G ≫ ·) (F.map_id _)).trans (Category.comp_id G)))).mp
      (hedge (Edge.mk' e) h₀ h₁ hε)
  let ψ : ∀ X : PointedTuple C, F.obj X ⟶ (CatFamily.productObj
      (PresentableFamily.toCatFamily ⟨X.index.card, fun i => V (X.obj i)⟩)).carrier :=
    fun X => piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)
  have hchain : ∀ (e : K _⦋1⦌)
      (g : toFinPtd.obj (e.1.1.1.obj SpanShape.span) ⟶
        toFinPtd.obj (e.1.1.1.obj (SpanShape.point 1))),
      toFinPtd.map (e.1.1.1.map (homOfLE SpanShape.point_one_le_span)) ≫ g = 𝟙 _ →
      e.1.2 = ComposableArrows.mk₁
        (toFinPtd.map (e.1.1.1.map (homOfLE SpanShape.firstPoint_le_span)) ≫ g) :=
    fun e g hg => SpanShape.eq_mk₁_of_legs e.2 hg
  have hleg : ∀ e : K _⦋1⦌,
      IsIso (toFinPtd.map (e.1.1.1.map (homOfLE SpanShape.point_one_le_span))) := fun e => by
    have : IsIso ((SpanShape.lastFunctor 1 ⋙ e.1.2).map
        (homOfLE SpanShape.point_one_le_span.{u})) := by
      have := SpanShape.isIso_lastFunctor_map SpanShape.point_one_le_span.{u} rfl
      exact Functor.map_isIso e.1.2 _
    change IsIso ((e.1.1.1 ⋙ toFinPtd).map _)
    rw [Functor.congr_hom e.2]
    infer_instance
  obtain ⟨Φ, hΦ, hΦv, hΦF, hΦc⟩ := PrLTensor.exists_lift_of_equivalences.{w} Φ₀
    (proj F toFinPtd : K ⟶ NFin.{u + 1})
    (fun x => ⟨(x.1.1.1.obj SpanShape.firstPoint).index.card,
      fun i => V ((x.1.1.1.obj SpanShape.firstPoint).obj i)⟩)
    (fun x => ComposableArrows.ext₀ (Functor.congr_obj x.2 (SpanShape.firstPoint)).symm)
    (fun x => c x ≫ ψ (x.1.1.1.obj SpanShape.firstPoint)) (fun x => (hc x).comp (hψ _))
    (fun {x y} a => by
      obtain ⟨e, hx, hy⟩ := a
      subst hx hy
      obtain ⟨G, ε, o₂, h₀, h₁, hε, ho₂, hi₂, hG⟩ := hpush
        (e.1.1.1.map (homOfLE SpanShape.point_one_le_span)) (hleg e)
        (e.1.1.2.terminal SpanShape.point_one_le_span rfl)
      obtain ⟨o₁, ho₁, hi₁, hf⟩ := hmul (e.1.1.1.map (homOfLE SpanShape.firstPoint_le_span))
      refine ⟨o₁ ≫ o₂, PresentableFamily.isMultilinear_comp ho₁ ho₂,
        (hchain e (CatFamily.index o₂) (funext hi₂)).trans
          (congrArg ComposableArrows.mk₁ ?_), ?_⟩
      · exact funext fun i =>
          congrArg (fun z => Option.bind z (CatFamily.index o₂)) (congrFun hi₁ i).symm
      · have := hF (e.1.1.1.obj (SpanShape.point 1))
        have h := (hval e G ε h₀ h₁ hε).comp_right (ψ _)
        have hA := hG.comp_left (F.map (e.1.1.1.map (homOfLE SpanShape.firstPoint_le_span)))
        have hB := hf.comp_right (CatFamily.productHom o₂)
        have h' := (hA.trans ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _)
          (Category.assoc _ _ _)).mp hB)).comp_left (c (K.δ 1 e))
        refine (congrArg (fun z => AreNaturallyEquivalent _ (_ ≫ z))
          (CatFamily.productHom_comp o₁ o₂)).mpr ?_
        exact (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _)
          (Category.assoc _ _ _).symm).mp (((congrArg (AreNaturallyEquivalent _)
            ((Category.assoc _ _ _).trans (congrArg (c _ ≫ ·) (Category.assoc _ _ _)))).mp
              h).trans h'))
  refine ⟨Φ₀, Φ, hΦ₀, hΦ, hΦv, hΦF, fun e hi hiso hent => ?_⟩
  let b := e.1.1.1.map (homOfLE SpanShape.point_one_le_span)
  let f := e.1.1.1.map (homOfLE SpanShape.firstPoint_le_span)
  have : IsIso b := hiso SpanShape.point_one_le_span rfl
  have hm : ∀ i j (h : (f ≫ inv b).index i = some j), IsIso ((f ≫ inv b).map i j h) := by
    intro i j h
    obtain ⟨l, hl, hl'⟩ := Option.bind_eq_some_iff.1 h
    rw [PointedTuple.comp_map f (inv b) hl hl' h]
    have hb : b.index j = some l := by
      obtain ⟨j', hj', hl''⟩ := Option.bind_eq_some_iff.1
        (congrFun (congrArg (fun g => PointedTuple.Hom.index g) (IsIso.inv_hom_id b)) l)
      obtain rfl : j' = j := Option.some.inj (hj'.symm.trans hl')
      exact hl''
    have := hent SpanShape.point_one_le_span j l hb
    have := hent SpanShape.firstPoint_le_span i l hl
    have hl₂ : (inv b ≫ b).index l = some l := by rw [IsIso.inv_hom_id]; rfl
    have key : ∀ (g : _ ⟶ _) (_ : g = 𝟙 (e.1.1.1.obj SpanShape.span)) (h : g.index l = some l),
        g.map l l h = 𝟙 _ := by
      rintro _ rfl h
      rfl
    have h₁ : b.map j l hb ≫ (inv b).map l j hl' = 𝟙 _ :=
      (PointedTuple.comp_map (inv b) b hl' hb hl₂).symm.trans (key _ (IsIso.inv_hom_id b) hl₂)
    have : IsIso (b.map j l hb) := ‹_›
    have : IsIso ((inv b).map l j hl') := IsIso.of_isIso_fac_left h₁
    infer_instance
  have hinert : FinPtd.IsInert (toFinPtd.map (f ≫ inv b)) := by
    have := hchain e (toFinPtd.map (inv b)) (by rw [← toFinPtd.map_comp, IsIso.hom_inv_id]; rfl)
    rw [toFinPtd.map_comp]
    exact (congrArg NFin.IsInertEdge this).mp hi
  obtain ⟨o, ho, hoi, hop⟩ :=
    PointedTuple.exists_isUniversalHom_of_inert F V ev hev (f ≫ inv b) hinert hm
  refine hΦc (Edge.mk' e) o ho
    ((hchain e (toFinPtd.map (inv b)) (by rw [← toFinPtd.map_comp, IsIso.hom_inv_id]; rfl)).trans
      (congrArg ComposableArrows.mk₁ (hoi.trans (toFinPtd.map_comp f (inv b))).symm)) ?_
  have := hF (e.1.1.1.obj SpanShape.span)
  have := hF (e.1.1.1.obj (SpanShape.point 1))
  have hex := e.1.1.2.terminal SpanShape.point_one_le_span (x := SpanShape.point 1) rfl
  have hv := hval e (F.map (inv b)) (fst _ _)
    ((lift_fst _ _).trans ((F.map_id _).symm.trans
      ((congrArg F.map (IsIso.inv_hom_id b).symm).trans (F.map_comp _ _))))
    (lift_fst _ _) (fun d => by
      have h := isTerminalArrow_of_isIso (F.map b) hex d
      rw [← Functor.map_inv] at h
      refine (congrArg (IsTerminalArrow _ _) ?_).mp h
      exact ((congrArg (homotopyTrace · d) (Category.comp_id (fst _ Δ[1]))).symm.trans
        (homotopyTrace_fst (𝟙 _) d)).symm)
  have h := hv.comp_right (ψ _)
  have h' := ((congrArg (AreNaturallyEquivalent · _)
    (congrArg (· ≫ ψ _) (F.map_comp f (inv b)))).mp hop).comp_left (c (K.δ 1 e))
  exact (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _)
    (Category.assoc _ _ _).symm).mp (((congrArg (AreNaturallyEquivalent _)
      (Category.assoc _ _ _)).mp h).trans h')

end spanDiagramsOver

end InfinityCat

end
