import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeSpans
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.UniversalTransport
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Segal
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Free left modules have universal arrows to the underlying object

An arrow to the underlying object of a left module that is free with respect to the span of the
left module is universal to the underlying functor of the fibre, as soon as every object over the
set without points has one free arrow that is universal: free arrows are unique there and go to
free arrows along the transport that forgets all points, which detects universality (Lurie,
*Higher algebra*, Proposition 4.2.4.2 and Definition 4.5.1.3).

## Main results

* `InfinityCat.leftModuleFamily.isUniversalArrow_of_free_zero`
* `InfinityCat.leftModuleFamily.isUniversalArrow_of_free`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.LocalizationExistence (pairEdge)

namespace InfinityCat

namespace IsCommutativeModule

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (h : IsCommutativeModule q s r)

/-- The index of the class of an edge over a degenerate edge is invertible. -/
theorem isIso_index_homMk {a b : M _⦋0⦌} (e : Edge a b) {v : (NMarked.{u} Unit) _⦋0⦌}
    (he : s.app _ e.edge = (NMarked.{u} Unit).σ 0 v) :
    IsIso ((h.toPairsHo ⋙ pairsIndex q).map (HomotopyCategory.homMk e.toTruncated)) :=
  h.map_homMk_mem (MorphismProperty.isomorphisms _) e
    (MorphismProperty.isomorphisms.infer_property (𝟙 (nerveEquiv v)))
    (he.trans (mk₁_id_eq (D := MarkedFin.{u} Unit) (s := v)).symm)

/-- An edge over a degenerate edge with invertible image in `q` has invertible image in the fibre
product of the bases. -/
theorem isIso_toPairsHo_homMk {a b : M _⦋0⦌} (e : Edge a b) {v : (NMarked.{u} Unit) _⦋0⦌}
    (he : s.app _ e.edge = (NMarked.{u} Unit).σ 0 v) (hr : IsInvertibleEdge (e.map r)) :
    IsIso (h.toPairsHo.map (HomotopyCategory.homMk e.toTruncated)) := by
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hc : IsCoCartesianEdge q (r.app _ e.edge) :=
    isCoCartesianEdge_of_isInvertibleEdge inferInstance (e.map r)
      ((isInvertibleEdge_iff_edge _).1 hr)
  have := h.isIso_index_homMk e he
  have : IsIso ((pairsIndex q).map (h.toPairsHo.map (HomotopyCategory.homMk e.toTruncated))) := this
  exact isIso_of_isStronglyCocartesian_map (pairsIndex q) (h.isStronglyCocartesian_map_homMk e hc)

/-- The edges of the fibre over the set without points have invertible image in the fibre product
of the bases. -/
theorem isIso_toPairsHo_fibre_zero {a b : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    (e : Edge a b) :
    IsIso (h.toPairsHo.map
      (HomotopyCategory.homMk (e.map (fibre s (NMarked.pt 0)).ι).toTruncated)) := by
  refine h.isIso_toPairsHo_homMk (e.map (fibre s (NMarked.pt 0)).ι) (v := NMarked.pt 0)
    (app_fibre_edge (D := MarkedFin.{u} Unit) s (NMarked.pt 0) e.edge) ?_
  exact isInvertibleEdge_of_edge_eq
    (f := ((e.map (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt 0))).map
      (fibre q (NFin.pt 0)).ι)) rfl
    ((h.isSymmetricMonoidal.isInvertibleEdge_fibre_zero
      (e.map (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt 0)))).map _)

include h in
/-- Every object has a coCartesian edge that forgets all its points. -/
theorem exists_forgetEdge {n : ℕ} (y : (fibre s (NMarked.pt n) : SSet.{u}) _⦋0⦌) :
    ∃ (y₀ : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) (e : Edge y.1 y₀.1),
      IsCoCartesianEdge s e.edge ∧ s.app _ e.edge = (NMarked.forgetEdge Unit n).edge := by
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := h.isCoCartesianFibration.2 y.1 (NMarked.forgetEdge Unit n).edge
    ((NMarked.forgetEdge Unit n).src_eq.trans ((vertex_mem_fibre_iff s _ y.1).1 y.2).symm)
  exact ⟨⟨M.δ 0 c, (vertex_mem_fibre_iff s _ _).2 (by
    refine (δ_naturality_apply s 0 c).trans ?_
    rw [hc₂]
    exact (NMarked.forgetEdge Unit n).tgt_eq)⟩, Edge.mk c hc₁ rfl, hc₃, hc₂⟩

/-- The index of an edge that forgets all points sends no point to the marked one. -/
theorem avoidsMarked_forgetEdge {a b : M _⦋0⦌} (e : Edge a b) {n : ℕ}
    (he : s.app _ e.edge = (NMarked.forgetEdge Unit n).edge) :
    MarkedFin.avoidsMarked
      ((h.toPairsHo ⋙ pairsIndex q).map (HomotopyCategory.homMk e.toTruncated)) :=
  h.map_homMk_mem MarkedFin.avoidsMarked e
    (f := (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0))
    (fun _ => nofun) he

/-- An object of the fibre over the set without points lies over that set. -/
theorem pairsIndex_obj_fibre {n : ℕ} (y : (fibre s (NMarked.pt n) : SSet.{u}) _⦋0⦌) :
    (h.toPairsHo ⋙ pairsIndex q).obj (HomotopyCategory.mk y.1) = MarkedFin.of n := by
  rw [Functor.congr_obj h.toPairsHo_comp]
  exact congrArg nerveEquiv ((vertex_mem_fibre_iff s _ y.1).1 y.2)

/-- An arrow from the start of a cocartesian arrow to the set without points factors through it
when neither sends a point to the marked one. -/
theorem exists_factor_of_avoidsMarked {x y z : ((truncation 2).obj M).HomotopyCategory}
    {e : x ⟶ y} (φ : x ⟶ z)
    (hec : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map e) e)
    (he : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map e))
    (hφ : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map φ))
    (hy : (h.toPairsHo ⋙ pairsIndex q).obj y = MarkedFin.of 0)
    (hz : (h.toPairsHo ⋙ pairsIndex q).obj z = MarkedFin.of 0) :
    ∃ χ : y ⟶ z, e ≫ χ = φ := by
  let P := h.toPairsHo ⋙ pairsIndex q
  have hb : P.map φ = P.map e ≫ eqToHom (hy.trans hz.symm) :=
    MarkedFin.avoidsMarked.hom_ext hz hφ
      (MorphismProperty.RespectsIso.postcomp MarkedFin.avoidsMarked _ _ he)
  exact ⟨Functor.IsStronglyCocartesian.map P (P.map e) e hb φ,
    Functor.IsStronglyCocartesian.fac P (P.map e) e hb φ⟩

include h in
/-- A class between objects over the set without points is that of an edge of the fibre. -/
theorem exists_fibre_edge_zero {a b : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    (χ : HomotopyCategory.mk (V := (truncation 2).obj M) a.1 ⟶ HomotopyCategory.mk b.1) :
    ∃ e : Edge a b,
      HomotopyCategory.homMk (e.map (fibre s (NMarked.pt 0)).ι).toTruncated = χ := by
  have := h.quasicategory
  obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq χ
  let I := indexFunctor (D := MarkedFin.{u} Unit) (X := M) s
  have : I.IsHomLift (𝟙 (nerveEquiv (NMarked.pt.{u} (ι := Unit) 0)))
      (HomotopyCategory.homMk ε.toTruncated) :=
    IsHomLift.of_fac' _ _ _ (congrArg nerveEquiv ((vertex_mem_fibre_iff s _ a.1).1 a.2))
      (congrArg nerveEquiv ((vertex_mem_fibre_iff s _ b.1).1 b.2)) (by
        have key : ∀ {x y : MarkedFin.{u} Unit} (f g : x ⟶ y), x = MarkedFin.of 0 → f = g := by
          rintro x y f g rfl
          exact funext fun i => Fin.elim0 i
        exact key _ _ (congrArg nerveEquiv ((vertex_mem_fibre_iff s _ a.1).1 a.2)))
  obtain ⟨e, he⟩ := exists_fibre_edge (D := MarkedFin.{u} Unit) s (NMarked.pt 0) ε
  exact ⟨e, congrArg (fun z => HomotopyCategory.homMk (Edge.toTruncated z)) he⟩

end IsCommutativeModule

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} {U : leftModuleFamily q s r A ⟶ M}

/-- The value at `[1]` of a morphism over the set without points has invertible image in the
fibre product of the bases. -/
theorem isIso_toPairsHo_value (h : IsCommutativeModule q s r)
    {x y : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : (toBase q s r A).app _ e.edge = (NMarked Unit).σ 0 (NMarked.pt 0)) :
    IsIso (h.toPairsHo.map (HomotopyCategory.homMk
      ((pairEdge (Edge.id (NDelta.pt fun _ => ⦋1⦌)) e).map (value q s r A)).toTruncated)) := by
  let k : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋1⦌
  let φ : NDelta.{u} 1 ⊗ NMarked.{u} Unit ⟶ NMarked.{u} Unit :=
    MonoidalClosed.uncurry (NMarked.addSteps.{u} ())
  refine h.isIso_toPairsHo_homMk _ (v := φ.app _ (k, NMarked.pt 0)) ?_
    (isInvertibleEdge_value_toAlgebra A h e he k)
  refine (congrArg (fun g : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ NMarked.{u} Unit =>
    g.app (op ⦋1⦌) ((NDelta.{u} 1).σ 0 k, e.edge)) (value_comp A)).trans ?_
  refine Eq.trans ?_ (σ_naturality_apply φ 0 (k, NMarked.pt 0))
  exact congrArg (φ.app (op ⦋1⦌)) (Prod.ext rfl he)

/-- The class of the value at `[1]` of a coCartesian morphism is cocartesian. -/
theorem isStronglyCocartesian_value (h : IsCommutativeModule q s r)
    {x y : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌} (f : Edge x y)
    (hf : IsCoCartesianEdge (toBase q s r A) f.edge) :
    (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map (HomotopyCategory.homMk
        ((pairEdge (Edge.id (NDelta.pt fun _ => ⦋1⦌)) f).map (value q s r A)).toTruncated))
      (HomotopyCategory.homMk
        ((pairEdge (Edge.id (NDelta.pt fun _ => ⦋1⦌)) f).map (value q s r A)).toTruncated) :=
  h.isStronglyCocartesian_homMk _ (isCoCartesianEdge_value A h f.edge hf (NDelta.pt fun _ => ⦋1⦌))

section

variable (h : IsCommutativeModule q s r) (hU : IsUnderlyingFunctor q s r A U)
  {H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M} (hs : H ≫ s = fst _ _ ≫ toBase q s r A)
  (h₀ : ι₀ ≫ H = valueAtZero q s r A)
  (hc : ∀ x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
    IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
  (h₁ : ι₁ ≫ H = U)
  (hz : ∀ y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌,
    ∃ (x : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
      (a : Edge y ((fibreMap U hU.comp_base (NMarked.pt 0)).app _ x)),
      IsUniversalArrow (fibreMap U hU.comp_base (NMarked.pt 0)) a ∧
        IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1) (spanFirst H h₀ h₁ x.1)
          (HomotopyCategory.homMk (a.map (fibre s (NMarked.pt 0)).ι).toTruncated))

include hs hc hz in
/-- Free arrows over the set without points are universal. -/
theorem isUniversalArrow_of_free_zero {y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    {x : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    (a : Edge y ((fibreMap U hU.comp_base (NMarked.pt 0)).app _ x))
    (ha : IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1) (spanFirst H h₀ h₁ x.1)
      (HomotopyCategory.homMk (a.map (fibre s (NMarked.pt 0)).ι).toTruncated)) :
    IsUniversalArrow (fibreMap U hU.comp_base (NMarked.pt 0)) a := by
  have := h.quasicategory
  have hsc := h.isCoCartesianFibration
  have := hsc.1
  have := (isCoCartesianFibration_toBase A h).1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  obtain ⟨x₁, a₁, hu₁, hf₁⟩ := hz y
  obtain ⟨g, ⟨t⟩⟩ := hu₁.exists_compStruct a
  let ι₀' := (fibre s (NMarked.pt.{u} (ι := Unit) 0)).ι
  let ιT := (fibre (toBase q s r A) (NMarked.pt 0)).ι
  let gT : Edge x₁.1 x.1 := g.map ιT
  have hg : (toBase q s r A).app _ (g.map ιT).edge = (NMarked Unit).σ 0 (NMarked.pt 0) :=
    app_fibre_edge (D := MarkedFin.{u} Unit) (toBase q s r A) (NMarked.pt 0) g.edge
  have sq : HomotopyCategory.homMk (a₁.map ι₀').toTruncated ≫
      HomotopyCategory.homMk (gT.map U).toTruncated =
        HomotopyCategory.homMk (a.map ι₀').toTruncated :=
    HomotopyCategory.homMk_comp_homMk (t.map ι₀').toTruncated
  have := isIso_toPairsHo_value h gT hg
  let φ : HomotopyCategory.mk (V := (truncation 2).obj M) y.1 ⟶
      HomotopyCategory.mk (U.app _ x.1) := HomotopyCategory.homMk (a.map ι₀').toTruncated
  let φ₁ : HomotopyCategory.mk (V := (truncation 2).obj M) y.1 ⟶
      HomotopyCategory.mk (U.app _ x₁.1) := HomotopyCategory.homMk (a₁.map ι₀').toTruncated
  replace ha : IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1)
    (spanFirst H h₀ h₁ x.1) φ := ha
  replace hf₁ : IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x₁.1)
    (spanFirst H h₀ h₁ x₁.1) φ₁ := hf₁
  have : IsIso (h.toPairsHo.map φ) := h.isIso_toPairsHo_fibre_zero a
  have : IsIso (h.toPairsHo.map φ₁) := h.isIso_toPairsHo_fibre_zero a₁
  have hUg : s.app _ ((g.map ιT).map U).edge = (NMarked Unit).σ 0 (NMarked.pt 0) :=
    (congrArg (fun φ => φ.app (op ⦋1⦌) (g.map ιT).edge) hU.comp_base).trans hg
  have := h.isIso_index_homMk (gT.map U) hUg
  obtain ⟨hl₁, hl₁m⟩ := spanLast_spec h hs h₀ hc h₁ x₁.1
  obtain ⟨hl, hlm⟩ := spanLast_spec h hs h₀ hc h₁ x.1
  have key : IsIso (HomotopyCategory.homMk (gT.map U).toTruncated) :=
    hf₁.isIso_of_morphism MarkedFin.avoidsMarked
      (fun c hT hcc => h.isStronglyCartesian_homotopy c hT hcc) ha hl₁m hlm
      (h.isStronglyCartesian_homotopy _ hlm hl)
      (spanLast_square h h₀ h₁ gT) (spanFirst_square h h₀ h₁ gT) sq
  have hgU : IsInvertibleEdge (g.map (fibreMap U hU.comp_base (NMarked.pt 0))) :=
    isInvertibleEdge_fibre_of_map hsc _
      ((isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_iff_isIso_class _).2 key))
  exact hu₁.of_isInvertibleEdge g (hU.isConservative_fibreMap h g hgU) t

include hs hc hz in
/-- **Free arrows are universal**, over any set. -/
theorem isUniversalArrow_of_free {n : ℕ} {y : (fibre s (NMarked.pt n) : SSet.{u}) _⦋0⦌}
    {x : (fibre (toBase q s r A) (NMarked.pt n) : SSet.{u}) _⦋0⦌}
    (a : Edge y ((fibreMap U hU.comp_base (NMarked.pt n)).app _ x))
    [IsIso (h.toPairsHo.map
      (HomotopyCategory.homMk (a.map (fibre s (NMarked.pt n)).ι).toTruncated))]
    (ha : IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1) (spanFirst H h₀ h₁ x.1)
      (HomotopyCategory.homMk (a.map (fibre s (NMarked.pt n)).ι).toTruncated)) :
    IsUniversalArrow (fibreMap U hU.comp_base (NMarked.pt n)) a := by
  have := h.quasicategory
  have h' := isCommutativeModule A h
  let P := h.toPairsHo ⋙ pairsIndex q
  obtain ⟨y₀, e, he, hes⟩ := h.exists_forgetEdge y
  obtain ⟨x₀, f, hf, hfs⟩ := h'.exists_forgetEdge x
  have hUf := hU.isCoCartesianEdge_map h _ hf
  have hUfs : s.app _ (f.map U).edge = (NMarked.forgetEdge Unit n).edge :=
    (congrArg (fun φ => φ.app (op ⦋1⦌) f.edge) hU.comp_base).trans hfs
  have hy₀ := h.pairsIndex_obj_fibre y₀
  have hx₀ := h.pairsIndex_obj_fibre ((fibreMap U hU.comp_base (NMarked.pt 0)).app _ x₀)
  let φ : HomotopyCategory.mk (V := (truncation 2).obj M) y.1 ⟶
      HomotopyCategory.mk (U.app _ x.1) :=
    HomotopyCategory.homMk (a.map (fibre s (NMarked.pt n)).ι).toTruncated
  let ψ : HomotopyCategory.mk (V := (truncation 2).obj M) (U.app _ x.1) ⟶
      HomotopyCategory.mk (U.app _ x₀.1) := HomotopyCategory.homMk (f.map U).toTruncated
  replace ha : IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1)
    (spanFirst H h₀ h₁ x.1) φ := ha
  have hφ : IsIso (h.toPairsHo.map φ) := ‹_›
  have : IsIso (P.map φ) := Functor.map_isIso (pairsIndex q) (h.toPairsHo.map φ)
  have hφψ : MarkedFin.avoidsMarked (P.map (φ ≫ ψ)) := by
    rw [P.map_comp]
    exact MorphismProperty.RespectsIso.precomp MarkedFin.avoidsMarked (P.map φ) _
      (h.avoidsMarked_forgetEdge (f.map U) hUfs)
  obtain ⟨χ, hχ⟩ := h.exists_factor_of_avoidsMarked (φ ≫ ψ) (h.isStronglyCocartesian_homMk e he)
    (h.avoidsMarked_forgetEdge e hes) hφψ hy₀ hx₀
  obtain ⟨a₀, ha₀⟩ := h.exists_fibre_edge_zero
    (b := (fibreMap U hU.comp_base (NMarked.pt 0)).app _ x₀) χ
  let φ₀ : HomotopyCategory.mk (V := (truncation 2).obj M) y₀.1 ⟶
      HomotopyCategory.mk (U.app _ x₀.1) :=
    HomotopyCategory.homMk (a₀.map (fibre s (NMarked.pt 0)).ι).toTruncated
  have sq : HomotopyCategory.homMk e.toTruncated ≫ φ₀ = φ ≫ ψ :=
    (congrArg (_ ≫ ·) ha₀).trans hχ
  have : IsIso (P.map φ₀) := h.isIso_index_homMk (a₀.map (fibre s (NMarked.pt 0)).ι)
    (app_fibre_edge (D := MarkedFin.{u} Unit) s (NMarked.pt 0) a₀.edge)
  have hfree₀ : IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x₀.1)
      (spanFirst H h₀ h₁ x₀.1) φ₀ :=
    ha.transport (fun x _ f => h.exists_cocartesian_homotopy x f)
      (fun φ' hφ' => h.map_cocartesian_homotopy _ φ' hφ') (h.isStronglyCocartesian_homMk e he)
      (isStronglyCocartesian_value h f hf) (h.isStronglyCocartesian_homMk (f.map U) hUf)
      (spanLast_square h h₀ h₁ f) (spanFirst_square h h₀ h₁ f) sq
  refine h.isUniversalArrow_of_transport h' hU.comp_base hU.comp_algebra
    (hU.isCoCartesianEdge_map h) a ?_ a₀ e f he hf hes hfs sq
    (isUniversalArrow_of_free_zero h hU hs h₀ hc h₁ hz a₀ hfree₀)
  have := h.isIsofibration.2.1
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let L := pullback.lift r s h.comp_eq
  have hL : IsInvertibleEdge ((a.map (fibre s (NMarked.pt n)).ι).map L) :=
    (isInvertibleEdge_iff_isIso_class _).2 ((inferInstanceAs (IsIso (h.toPairsHo.map φ))))
  refine isInvertibleEdge_fibre_of_map h.isSymmetricMonoidal.isCoCartesianFibration _ ?_
  have := (isInvertibleEdge_iff_edge _).1 (hL.map (pullback.fst q NMarked.collapse))
  refine Eq.mp (congrArg V.IsInvertibleEdge ?_) this
  exact congrArg (fun φ => φ.app (op ⦋1⦌) (a.map (fibre s (NMarked.pt n)).ι).edge)
    (pullback.lift_fst r s h.comp_eq)

end

end leftModuleFamily

end InfinityCat
