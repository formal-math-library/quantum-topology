import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Associated
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarColimits
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.EquivalentMaps
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Line
import Canon.Lemmas.InfinityCat.BarPushforward
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.StableFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.Tuples
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreColimit

/-!
# Good relative tensor products in a relative nerve

The relative nerve of a monoidal quasicategory has good relative tensor products exactly when the
bar colimits of the monoidal quasicategory exist and are preserved by tensoring. So it is for the
axes of the relative nerve of an `E_n`-monoidal quasicategory.

## Main results

* `InfinityCat.isDeltaMonoidal_diagramBase`
* `InfinityCat.hasGoodRelativeTensorProducts_diagramBase_iff`
* `InfinityCat.hasGoodRelativeTensorProducts_iff_hasBarColimits`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory Limits
open HigherCat.Bridge (diagramBase innerFibration_diagramBase)
open Canon (NerveSection MultiSimplex EnMonoidalQuasicategory)

namespace InfinityCat

/-- A map into the core carries edges to equivalences. -/
theorem isEquivalenceEdge_app_of_range_le_core {K X : SSet.{u}} {f : K ⟶ X}
    (h : SSet.Subcomplex.range f ≤ SSet.core X) (e : K _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' (f.app _ e)) :=
  isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (X.map_id_apply (op ⦋1⦌) (f.app _ e))
    (h (op ⦋1⦌) ⟨e, rfl⟩ (𝟙 _))

/-- The relative nerve of an `E_n`-monoidal quasicategory has `n` compatible tensor products. -/
theorem isDeltaMonoidal_diagramBase {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) :
    IsDeltaMonoidal n (diagramBase C.diagram) := by
  have hq : ∀ c, Quasicategory (C.diagram.obj c) := C.isQuasicategory
  have hp : IsCoCartesianFibration (diagramBase C.diagram) := isCoCartesianFibration_diagramBase
  have := hp.1
  refine ⟨hp, fun I => ?_⟩
  choose F hF using fun c => hp.exists_isAssociatedFunctor (NDelta.cellEdge.{u} I c)
  refine ⟨F, hF, ?_⟩
  let e₁ := fibreValueIso C.diagram (MultiSimplex.one n)
  let e₂ := fibreValueIso C.diagram (I : MultiSimplex n)
  have qQ : Quasicategory (∏ᶜ fun _ : DeltaN.Cell I =>
      (fibre (diagramBase C.diagram) (NDelta.corolla.{u} n) : SSet.{u})) :=
    quasicategory_pi _
  have h₁ : IsCategoricalEquivalence_o (e₂.hom ≫
      (Pi.lift fun c : DeltaN.Cell I => C.diagram.map (MultiSimplex.cellMap c).op) ≫
        Limits.Pi.map fun _ : DeltaN.Cell I => e₁.inv) :=
    (isCategoricalEquivalence_of_isIso e₂.hom).comp ((C.segal I).comp_isIso _)
  rw [isEquivalence_iff_isCategoricalEquivalence]
  refine h₁.congr_areEquivalentMaps (AreEquivalentMaps.pi fun c => ?_)
  have h := (areEquivalentMaps_of_isAssociatedFunctor (F := C.diagram)
    (MultiSimplex.cellMap c) (J := (I : MultiSimplex n)) (J' := MultiSimplex.one n) (hF c)).symm
  refine (AreEquivalentMaps.of_eq ?_).trans ((h.postcomp e₁.inv).trans (AreEquivalentMaps.of_eq ?_))
  · simp only [Category.assoc, Pi.map_π, Pi.lift_π_assoc, e₂]
  · exact (Category.assoc _ _ _).trans ((congrArg (F c ≫ ·) e₁.hom_inv_id).trans
      ((Category.comp_id _).trans (Pi.lift_π F c).symm))

variable (D : EnMonoidalQuasicategory.{u} 1)

/-- The fibre over the corolla of a relative nerve. -/
abbrev nerveUnderlying : SSet.{u} :=
  (deltaUnderlying 1 (diagramBase D.diagram) : SSet.{u})

/-- The underlying quasicategory of a relative nerve is the value at the corolla. -/
abbrev underlyingIso : nerveUnderlying D ≅ D.diagram.obj (op (MultiSimplex.one 1)) :=
  fibreValueIso D.diagram (MultiSimplex.one 1)

/-- The fibre of a relative nerve over `[2]` is the value there. -/
abbrev pairsIso : (fibre (diagramBase D.diagram) (NDelta.pt.{u} DeltaN.two) : SSet.{u}) ≅
    D.diagram.obj (op MultiSimplex.two) :=
  fibreValueIso D.diagram MultiSimplex.two

/-- The active edge from `[2]` to `[1]` is the long edge. -/
theorem longEdge_eq : MultiSimplex.longEdge =
    (fun _ => SimplexCategory.δ 1 : MultiSimplex.one 1 ⟶ MultiSimplex.two) :=
  funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y => match y with
    | 0 => rfl
    | 1 => rfl))

/-- A tensor functor of the relative nerve is, up to equivalence, a map into the value at `[2]`
with the given cells followed by the long edge. -/
theorem exists_lift_of_isBinaryTensor {A B T : nerveUnderlying D ⟶ nerveUnderlying D}
    (h : IsBinaryTensor (diagramBase D.diagram) A B T) :
    ∃ L : D.diagram.obj (op (MultiSimplex.one 1)) ⟶ D.diagram.obj (op MultiSimplex.two),
      AreEquivalentMaps (L ≫ D.diagram.map (MultiSimplex.cellMap fun _ => (0 : Fin 2)).op)
          ((underlyingIso D).inv ≫ A ≫ (underlyingIso D).hom) ∧
        AreEquivalentMaps (L ≫ D.diagram.map (MultiSimplex.cellMap fun _ => (1 : Fin 2)).op)
          ((underlyingIso D).inv ≫ B ≫ (underlyingIso D).hom) ∧
        AreEquivalentMaps (L ≫ D.diagram.map MultiSimplex.longEdge.op)
          ((underlyingIso D).inv ≫ T ≫ (underlyingIso D).hom) := by
  have hq : ∀ c, Quasicategory (D.diagram.obj c) := D.isQuasicategory
  have := innerFibration_diagramBase hq
  obtain ⟨F, T₀, L, hF, hT₀, rfl, hA, hB⟩ := h
  refine ⟨(underlyingIso D).inv ≫ L ≫ (pairsIso D).hom, ?_, ?_, ?_⟩
  · have h₁ := areEquivalentMaps_of_isAssociatedFunctor (F := D.diagram)
      (MultiSimplex.cellMap fun _ => (0 : Fin 2)) (hF 0)
    refine (AreEquivalentMaps.of_eq ?_).trans (((h₁.symm.precomp L).precomp
      (underlyingIso D).inv).trans ?_)
    · simp only [Category.assoc]
    · refine (AreEquivalentMaps.of_eq ?_).trans
        ((hA.areEquivalentMaps.postcomp (underlyingIso D).hom).precomp (underlyingIso D).inv)
      simp only [Category.assoc]
      rfl
  · have h₁ := areEquivalentMaps_of_isAssociatedFunctor (F := D.diagram)
      (MultiSimplex.cellMap fun _ => (1 : Fin 2)) (hF 1)
    refine (AreEquivalentMaps.of_eq ?_).trans (((h₁.symm.precomp L).precomp
      (underlyingIso D).inv).trans ?_)
    · simp only [Category.assoc]
    · refine (AreEquivalentMaps.of_eq ?_).trans
        ((hB.areEquivalentMaps.postcomp (underlyingIso D).hom).precomp (underlyingIso D).inv)
      simp only [Category.assoc]
      rfl
  · have h₁ := areEquivalentMaps_of_isAssociatedFunctor (F := D.diagram)
      (fun _ => SimplexCategory.δ 1 : MultiSimplex.one 1 ⟶ MultiSimplex.two) hT₀
    rw [longEdge_eq]
    refine (AreEquivalentMaps.of_eq ?_).trans (((h₁.symm.precomp L).precomp
      (underlyingIso D).inv).trans
      (AreEquivalentMaps.of_eq ?_))
    · simp only [Category.assoc]
    · simp only [Category.assoc]
      rfl

/-- A map into the value at `[2]` gives a tensor functor of the relative nerve with its cells as
factors and its long edge as product. -/
theorem exists_isBinaryTensor_of_lift
    (L : D.diagram.obj (op (MultiSimplex.one 1)) ⟶ D.diagram.obj (op MultiSimplex.two))
    {A B : nerveUnderlying D ⟶ nerveUnderlying D}
    (hA : AreEquivalentMaps (L ≫ D.diagram.map (MultiSimplex.cellMap fun _ => (0 : Fin 2)).op)
      ((underlyingIso D).inv ≫ A ≫ (underlyingIso D).hom))
    (hB : AreEquivalentMaps (L ≫ D.diagram.map (MultiSimplex.cellMap fun _ => (1 : Fin 2)).op)
      ((underlyingIso D).inv ≫ B ≫ (underlyingIso D).hom)) :
    ∃ T, IsBinaryTensor (diagramBase D.diagram) A B T ∧
      AreEquivalentMaps (L ≫ D.diagram.map MultiSimplex.longEdge.op)
        ((underlyingIso D).inv ≫ T ≫ (underlyingIso D).hom) := by
  have hq : ∀ c, Quasicategory (D.diagram.obj c) := D.isQuasicategory
  have hp : IsCoCartesianFibration (diagramBase D.diagram) := isCoCartesianFibration_diagramBase
  have := hp.1
  choose F hF using fun i : Fin 2 =>
    hp.exists_isAssociatedFunctor (NDelta.cellEdge.{u} DeltaN.two fun _ => i)
  obtain ⟨T₀, hT₀⟩ := hp.exists_isAssociatedFunctor NDelta.mulEdge.{u}
  let L₀ := (underlyingIso D).hom ≫ L ≫ (pairsIso D).inv
  have key : ∀ (f : MultiSimplex.one 1 ⟶ MultiSimplex.two)
      (G : (fibre (diagramBase D.diagram) (NDelta.pt.{u} DeltaN.two) : SSet.{u}) ⟶
        nerveUnderlying D)
      (_ : AreEquivalentMaps (G ≫ (underlyingIso D).hom)
        ((pairsIso D).hom ≫ D.diagram.map f.op)),
      AreEquivalentMaps ((L₀ ≫ G) ≫ (underlyingIso D).hom)
        ((underlyingIso D).hom ≫ L ≫ D.diagram.map f.op) := fun f G h => by
    refine (AreEquivalentMaps.of_eq (Category.assoc _ _ _)).trans ((h.precomp L₀).trans
      (AreEquivalentMaps.of_eq ?_))
    simp only [L₀, Category.assoc, Iso.inv_hom_id_assoc]
  have key' : ∀ (i : Fin 2) (P : nerveUnderlying D ⟶ nerveUnderlying D),
      AreEquivalentMaps (L ≫ D.diagram.map (MultiSimplex.cellMap fun _ => i).op)
        ((underlyingIso D).inv ≫ P ≫ (underlyingIso D).hom) →
      AreNaturallyEquivalent (L₀ ≫ F i) P := fun i P hP => by
    refine areNaturallyEquivalent_of_areEquivalentMaps ?_
    have h := ((key _ _ (areEquivalentMaps_of_isAssociatedFunctor (F := D.diagram)
      (MultiSimplex.cellMap fun _ => i) (hF i))).trans (hP.precomp (underlyingIso D).hom)).postcomp
        (underlyingIso D).inv
    exact (AreEquivalentMaps.of_eq (by simp)).trans (h.trans (AreEquivalentMaps.of_eq (by simp)))
  refine ⟨L₀ ≫ T₀, ⟨F, T₀, L₀, hF, hT₀, rfl, key' 0 A hA, key' 1 B hB⟩, ?_⟩
  rw [longEdge_eq]
  refine (AreEquivalentMaps.of_eq ?_).trans ((key _ _ (areEquivalentMaps_of_isAssociatedFunctor
    (F := D.diagram) (fun _ => SimplexCategory.δ 1 : MultiSimplex.one 1 ⟶ MultiSimplex.two)
    hT₀)).symm.precomp (underlyingIso D).inv)
  simp

/-- Bar colimits which are preserved by tensoring give good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_hasBarColimits (hbar : Canon.HasBarColimits D.diagram) :
    HasGoodRelativeTensorProducts (diagramBase D.diagram) := by
  have hq : ∀ c, Quasicategory (D.diagram.obj c) := D.isQuasicategory
  have := innerFibration_diagramBase hq
  refine ⟨isDeltaMonoidal_diagramBase D, fun A d G hA hG h₀ h₁ => ?_⟩
  obtain ⟨s, rfl⟩ := exists_cellAlg_eq A hA.1
  have hs := (isDeltaAlg_cellAlg_iff s).1 hA
  let e := underlyingIso D
  let bd := Canon.barDiagram s
  let d' := d ≫ e.hom
  have hd : AreEquivalentMaps (barChains ≫ bd) d' :=
    areEquivalentMaps_barDiagram s d G hG h₀ h₁
  obtain ⟨⟨η, hη⟩, hpres⟩ := hbar s hs
  obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
  rw [← hH] at hη
  have hc : IsColimitCylinder H.h _ := (isColimitCylinder_iff H).2 hη
  obtain ⟨k, z, hk, hkc⟩ := (exists_isColimitCylinder_barChains_iff bd).2 ⟨_, _, H.h₀, hc⟩
  refine ⟨?_, fun h x y T e₀ hh hT => ?_⟩
  · obtain ⟨k', z', hk', hk'c⟩ := exists_isColimitCylinder_congr hd hk hkc
    obtain ⟨H', hH', -⟩ := hk'c.exists_homotopy
    refine ⟨k' ≫ e.inv, e.inv.app _ z', ?_, ?_⟩
    · rw [← Category.assoc, hk']
      simp [d']
    · rw [isColimitCocone_iff_isColimitCylinder]
      exact (isColimitCylinder_comp_iso_iff e.symm (by rw [← hH']; exact H'.h₁)).2 hk'c
  obtain ⟨y', hy'⟩ : ∃ y', e.hom.app _ y = y' := ⟨_, rfl⟩
  have he : e.inv ≫ 𝟙 _ ≫ e.hom = 𝟙 _ := by simp
  have hey : e.inv ≫ const y ≫ e.hom = const y' := by
    rw [const_comp, comp_const, hy']
  -- the tensor functor as a map into the value at `[2]`
  obtain ⟨c, c', hne, L, hLc, hLc', hLT⟩ : ∃ (c c' : MultiSimplex.Cell MultiSimplex.two),
      c ≠ c' ∧ ∃ L : D.diagram.obj (op (MultiSimplex.one 1)) ⟶
        D.diagram.obj (op MultiSimplex.two),
      AreEquivalentMaps (L ≫ D.diagram.map (MultiSimplex.cellMap c).op) (const y') ∧
        AreEquivalentMaps (L ≫ D.diagram.map (MultiSimplex.cellMap c').op) (𝟙 _) ∧
          AreEquivalentMaps (L ≫ D.diagram.map MultiSimplex.longEdge.op)
            (e.inv ≫ T ≫ e.hom) := by
    rcases hT with hT | hT <;> obtain ⟨L, h₁, h₂, h₃⟩ := exists_lift_of_isBinaryTensor D hT
    · exact ⟨fun _ => 1, fun _ => 0, fun h => absurd (congrFun h 0) (by decide), L,
        h₂.trans (.of_eq hey), h₁.trans (.of_eq he), h₃⟩
    · exact ⟨fun _ => 0, fun _ => 1, fun h => absurd (congrFun h 0) (by decide), L,
        h₁.trans (.of_eq hey), h₂.trans (.of_eq he), h₃⟩
  -- tensoring preserves the colimit of the bar diagram
  have h₁' : IsColimitCylinder ((H.h ≫ L) ≫ D.diagram.map (MultiSimplex.cellMap c').op)
      ((D.diagram.map (MultiSimplex.cellMap c').op).app _ (L.app _ η.apex)) := by
    rw [Category.assoc]
    refine (IsColimitCylinder.comp_iff_of_equivalent H.h₁ hLc').2 ?_
    rw [Category.comp_id]
    exact hc
  have key := hpres c c' hne (bd ≫ L) (L.app _ η.apex) (H.toConstPostcomp L) ?_ ?_
    ((isColimitCylinder_comp_iff (H.toConstPostcomp L) _).1 h₁')
  · have h₂ : IsColimitCylinder ((H.h ≫ L) ≫ D.diagram.map MultiSimplex.longEdge.op)
        ((D.diagram.map MultiSimplex.longEdge.op).app _ (L.app _ η.apex)) :=
      (isColimitCylinder_comp_iff (H.toConstPostcomp L) _).2 key
    rw [Category.assoc] at h₂
    have h₃ : PreservesColimitOf (e.inv ≫ T ≫ e.hom) bd :=
      (PreservesColimitOf.of_isColimitCylinder H.h₀ hc h₂).congr_map hLT
    have h₄ : PreservesColimitOf (e.inv ≫ T ≫ e.hom) d' :=
      ((preservesColimitOf_barChains_iff _ H.h₀ hc).2 h₃).congr_diagram hd
    rw [isColimitCocone_iff_isColimitCylinder] at hh ⊢
    obtain ⟨H', hH', -⟩ := hh.exists_homotopy
    have hx : ι₁ ≫ h = const x := by rw [← hH']; exact H'.h₁
    have h₅ := h₄ (h ≫ e.hom) (e.hom.app _ x) (by rw [← Category.assoc, e₀])
      ((isColimitCylinder_comp_iso_iff e hx).2 hh)
    refine (isColimitCylinder_comp_iso_iff e ?_).1 ?_
    · rw [← Category.assoc, hx, const_comp]
    · have e' : (h ≫ e.hom) ≫ e.inv ≫ T ≫ e.hom = (h ≫ T) ≫ e.hom := by simp
      have e'' : (e.inv ≫ T ≫ e.hom).app _ (e.hom.app _ x) = e.hom.app _ (T.app _ x) := by
        show e.hom.app _ (T.app _ ((e.hom ≫ e.inv).app _ x)) = _
        rw [Iso.hom_inv_id]
        rfl
      rwa [e', e''] at h₅
  · show SSet.Subcomplex.range ((H.h ≫ L) ≫ D.diagram.map (MultiSimplex.cellMap c).op) ≤ _
    exact AreEquivalentMaps.range_le_core (x := y') ((AreEquivalentMaps.of_eq
      (Category.assoc _ _ _)).trans
      ((hLc.precomp H.h).trans (.of_eq (comp_const _ _))))
  · exact ((AreEquivalentMaps.of_eq (Category.comp_id bd).symm).trans
      ((hLc'.symm.precomp bd).trans (.of_eq (Category.assoc _ _ _).symm))).exists_homotopy

/-- Good relative tensor products give bar colimits which are preserved by tensoring. -/
theorem hasBarColimits_of_hasGoodRelativeTensorProducts
    (hgood : HasGoodRelativeTensorProducts (diagramBase D.diagram)) :
    Canon.HasBarColimits D.diagram := by
  have hq : ∀ c, Quasicategory (D.diagram.obj c) := D.isQuasicategory
  have hp : IsCoCartesianFibration (diagramBase D.diagram) := isCoCartesianFibration_diagramBase
  have := hp.1
  intro s hs
  obtain ⟨d, G, hG, h₀, h₁⟩ :=
    hp.exists_isActivePushforward_bar (cellAlg s) (cellAlg_diagramBase s)
  obtain ⟨⟨h, x, e₀, hh⟩, hpres⟩ :=
    hgood.2 (cellAlg s) d G ((isDeltaAlg_cellAlg_iff s).2 hs) hG h₀ h₁
  let e := underlyingIso D
  let bd := Canon.barDiagram s
  let d' := d ≫ e.hom
  have hd : AreEquivalentMaps (barChains ≫ bd) d' :=
    areEquivalentMaps_barDiagram s d G hG h₀ h₁
  have hx : ι₁ ≫ h = const x := hh.1
  have hh' : IsColimitCylinder (h ≫ e.hom) (e.hom.app _ x) :=
    (isColimitCylinder_comp_iso_iff e hx).2 (isColimitCocone_iff_isColimitCylinder.1 hh)
  have e₀' : ι₀ ≫ h ≫ e.hom = d' := by rw [← Category.assoc, e₀]
  obtain ⟨K, z, hK, hKc⟩ : ∃ K z, ι₀ ≫ K = bd ∧ IsColimitCylinder K z := by
    obtain ⟨k, z, hk, hkc⟩ := exists_isColimitCylinder_congr hd.symm e₀' hh'
    exact (exists_isColimitCylinder_barChains_iff bd).1 ⟨k, z, hk, hkc⟩
  refine ⟨?_, fun c c' hne dd w θ hcore ⟨μ, hμ⟩ hcolim => ?_⟩
  · obtain ⟨H, -, hη⟩ := hKc.exists_homotopy
    exact (show ι₀ ≫ K = Canon.barDiagram s from hK) ▸ ⟨_, hη⟩
  let π := fun a : MultiSimplex.Cell MultiSimplex.two => D.diagram.map (MultiSimplex.cellMap a).op
  let y' := (π c).app _ w
  let y := e.inv.app _ y'
  obtain ⟨L, hL⟩ := EnMonoidalQuasicategory.exists_lift_cells (C := D) (k := MultiSimplex.two)
    (A := D.underlying) fun a => if a = c then const y' else 𝟙 _
  have hLc : AreEquivalentMaps (L ≫ π c) (const y') := (hL c).trans (.of_eq (if_pos rfl))
  have hLc' : AreEquivalentMaps (L ≫ π c') (𝟙 _) := (hL c').trans (.of_eq (if_neg hne.symm))
  have hcells : ∀ a, a = c ∨ a = c' := fun a => by
    rcases eq_or_ne a c with h | h
    · exact Or.inl h
    · refine Or.inr (funext fun i => ?_)
      obtain rfl := Subsingleton.elim i 0
      have h₁ : (a 0 : ℕ) ≠ c 0 := fun e => h (funext fun i => by
        obtain rfl := Subsingleton.elim i 0; exact Fin.ext e)
      have h₂ : (c 0 : ℕ) ≠ c' 0 := fun e => hne (funext fun i => by
        obtain rfl := Subsingleton.elim i 0; exact Fin.ext e)
      have := (a 0).2; have := (c 0).2; have := (c' 0).2
      have h2 : (MultiSimplex.two 0).len = 2 := rfl
      exact Fin.ext (by omega)
  -- tensoring preserves the colimit of the bar diagram
  have hey : e.inv ≫ const y ≫ e.hom = const y' := by
    have hy : e.hom.app _ y = y' := by
      show (e.inv ≫ e.hom).app _ y' = y'
      rw [Iso.inv_hom_id]
      rfl
    rw [const_comp, comp_const, hy]
  have he : e.inv ≫ 𝟙 _ ≫ e.hom = 𝟙 _ := by simp
  obtain ⟨T, hT, hLT⟩ : ∃ T, (IsBinaryTensor (diagramBase D.diagram) (𝟙 _) (const y) T ∨
      IsBinaryTensor (diagramBase D.diagram) (const y) (𝟙 _) T) ∧
      AreEquivalentMaps (L ≫ D.diagram.map MultiSimplex.longEdge.op) (e.inv ≫ T ≫ e.hom) := by
    rcases hcells (fun _ => (0 : Fin 2)) with h | h <;>
      rcases hcells (fun _ => (1 : Fin 2)) with h' | h'
    · exact absurd (congrFun (h.trans h'.symm) 0) (by decide)
    · obtain ⟨T, a, b⟩ := exists_isBinaryTensor_of_lift D L (A := const y) (B := 𝟙 _)
        ((h ▸ hLc).trans (.of_eq hey.symm)) ((h' ▸ hLc').trans (.of_eq he.symm))
      exact ⟨T, Or.inr a, b⟩
    · obtain ⟨T, a, b⟩ := exists_isBinaryTensor_of_lift D L (A := 𝟙 _) (B := const y)
        ((h ▸ hLc').trans (.of_eq he.symm)) ((h' ▸ hLc).trans (.of_eq hey.symm))
      exact ⟨T, Or.inl a, b⟩
    · exact absurd (congrFun (h.trans h'.symm) 0) (by decide)
  have hbd : PreservesColimitOf (L ≫ D.diagram.map MultiSimplex.longEdge.op) bd := by
    have hTc := (isColimitCocone_iff_isColimitCylinder.1 (hpres h x y T e₀ hh hT))
    have hxT : ι₁ ≫ h ≫ T = const (T.app _ x) := by rw [← Category.assoc, hx, const_comp]
    have h₅ : IsColimitCylinder ((h ≫ e.hom) ≫ e.inv ≫ T ≫ e.hom)
        ((e.inv ≫ T ≫ e.hom).app _ (e.hom.app _ x)) := by
      have h₆ := (isColimitCylinder_comp_iso_iff e hxT).2 hTc
      have e' : (h ≫ e.hom) ≫ e.inv ≫ T ≫ e.hom = (h ≫ T) ≫ e.hom := by simp
      have e'' : (e.inv ≫ T ≫ e.hom).app _ (e.hom.app _ x) = e.hom.app _ (T.app _ x) := by
        show e.hom.app _ (T.app _ ((e.hom ≫ e.inv).app _ x)) = _
        rw [Iso.hom_inv_id]
        rfl
      rwa [e', e'']
    exact ((preservesColimitOf_barChains_iff _ hK hKc).1
      ((PreservesColimitOf.of_isColimitCylinder e₀' hh' h₅).congr_diagram hd.symm)).congr_map
        hLT.symm
  -- both cocones in the value at `[2]` are colimits
  have hpc : PreservesColimitOf (L ≫ D.diagram.map MultiSimplex.longEdge.op) (dd ≫ π c') :=
    hbd.congr_diagram (.of_homotopy μ hμ)
  have hθc' : IsColimitCylinder (θ.h ≫ π c') ((π c').app _ w) :=
    (isColimitCylinder_comp_iff θ _).2 hcolim
  have himage := hpc (θ.h ≫ π c') _ (by rw [← Category.assoc, θ.h₀]) hθc'
  have hweak := Canon.MultiSimplex.isWeakEquivalence_terminalFrom_nerve_barIndex
    MultiSimplex.longEdge
  have htwo : ∀ (k : _ ⊗ Δ[1] ⟶ D.diagram.obj (op MultiSimplex.two))
      (v : (D.diagram.obj (op MultiSimplex.two)) _⦋0⦌) (_ : ι₁ ≫ k = const v)
      (_ : SSet.Subcomplex.range (k ≫ π c) ≤ SSet.core _)
      (_ : IsColimitCylinder (k ≫ π c') ((π c').app _ v)), IsColimitCylinder k v :=
    fun k v hv hkc hkc' => IsColimitCylinder.of_pi (D.segal MultiSimplex.two) hv fun a => by
      have e₁ : Pi.lift π ≫ Pi.π (fun _ => D.diagram.obj (op (MultiSimplex.one 1))) a = π a :=
        Pi.lift_π _ _
      rw [e₁]
      rcases hcells a with ha | ha <;> rw [ha]
      · exact isColimitCylinder_of_range_le_core hweak
          (by rw [← Category.assoc, hv, const_comp]) hkc
      · exact hkc'
  have hθ : IsColimitCylinder θ.h w := htwo θ.h w θ.h₁ hcore hθc'
  let k' := θ.h ≫ π c' ≫ L
  have hk'₁ : ι₁ ≫ k' = const (L.app _ ((π c').app _ w)) := by
    simp only [k', θ.h₁_assoc, const_comp]
    rfl
  have hk' : IsColimitCylinder k' (L.app _ ((π c').app _ w)) := by
    refine htwo k' _ hk'₁ ?_ ?_
    · exact AreEquivalentMaps.range_le_core (x := y') ((AreEquivalentMaps.of_eq
        (by simp [k'])).trans ((hLc.precomp (θ.h ≫ π c')).trans (.of_eq (comp_const _ _))))
    · have e₁ : k' ≫ π c' = (θ.h ≫ π c') ≫ L ≫ π c' := by simp [k']
      rw [e₁]
      refine (IsColimitCylinder.comp_iff_of_equivalent (by rw [θ.h₁_assoc, const_comp]) hLc').2 ?_
      rw [Category.comp_id]
      exact hθc'
  have hdd : AreEquivalentMaps (dd ≫ π c' ≫ L) dd :=
    EnMonoidalQuasicategory.areEquivalentMaps_of_cells fun a => by
      rcases hcells a with ha | ha <;> rw [ha]
      · refine (AreEquivalentMaps.of_eq (by simp [π])).trans (((hLc.precomp (dd ≫ π c')).trans
          (.of_eq (comp_const _ _))).trans ?_)
        refine (AreEquivalentMaps.of_homotopy (Homotopy.ofCylinder (θ.h ≫ π c)
          (θ.h₀_assoc _) ((θ.h₁_assoc _).trans (const_comp _ _)))
          fun v => ?_).symm
        exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
          (isEquivalenceEdge_app_of_range_le_core hcore _)
      · exact (AreEquivalentMaps.of_eq (by simp [π])).trans ((hLc'.precomp (dd ≫ π c')).trans
          (.of_eq (Category.comp_id _)))
  have hfin : PreservesColimitOf (D.diagram.map MultiSimplex.longEdge.op) dd := by
    refine (PreservesColimitOf.of_isColimitCylinder (k := k') ?_ hk' ?_).congr_diagram hdd
    · show ι₀ ≫ θ.h ≫ π c' ≫ L = _
      rw [θ.h₀_assoc]
    · simpa [k'] using himage
  exact (isColimitCylinder_comp_iff θ _).1 (hfin θ.h w θ.h₀ hθ)

/-- The relative nerve of a monoidal quasicategory has good relative tensor products exactly when
the monoidal quasicategory has bar colimits preserved by tensoring. -/
theorem hasGoodRelativeTensorProducts_diagramBase_iff :
    HasGoodRelativeTensorProducts (diagramBase D.diagram) ↔ Canon.HasBarColimits D.diagram :=
  ⟨hasBarColimits_of_hasGoodRelativeTensorProducts D,
    hasGoodRelativeTensorProducts_of_hasBarColimits D⟩

/-- An axis of the relative nerve of an `E_n`-monoidal quasicategory has good relative tensor
products exactly when the bar colimits in that direction exist and are preserved by tensoring. -/
theorem hasGoodRelativeTensorProducts_iff_hasBarColimits {n : ℕ}
    (C : EnMonoidalQuasicategory.{u} n) (k : Fin n) {W : SSet.{u}} {r : W ⟶ NDelta.{u} 1}
    (hr : IsUnderlyingMonoidal (diagramBase C.diagram) k r) :
    HasGoodRelativeTensorProducts r ↔
      Canon.HasBarColimits ((MultiSimplex.lineThrough k).op ⋙ C.diagram) := by
  obtain ⟨-, t, sq⟩ := hr
  let e := sq.isoIsPullback _ _ (isPullback_lineNerve C.diagram k)
  have he : e.hom ≫ diagramBase ((MultiSimplex.lineThrough k).op ⋙ C.diagram) = r :=
    sq.isoIsPullback_hom_snd _ _ _
  rw [← he, hasGoodRelativeTensorProducts_comp_iff_of_rlp
    (MorphismProperty.rlp_of_isIso (MorphismProperty.monomorphisms SSet.{u}) e.hom)]
  exact hasGoodRelativeTensorProducts_diagramBase_iff (C.lineMonoidal k)

end InfinityCat
