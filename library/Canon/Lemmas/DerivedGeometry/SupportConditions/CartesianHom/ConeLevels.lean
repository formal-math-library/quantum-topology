import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.CechLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.CoproductPushout
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSection
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PairingRestriction
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration

/-!
# The levels over the apex of a cone

Let `L` be the diagram of the initial tuples of a corepresented map to `Y` and `β` a diagram with
homotopies to it from a constant diagram and from `L` along which its values are coproducts in
the homotopy category.  Then the fibre powers over the values of `β` are the fibre powers of the
base change to the constant value, so a left adjoint to the nerve of a category takes two
injections of index sets with disjoint images covering the target to a pushout over that value.

## Main results

* `DerivedGeometry.tuplePower.exists_isStronglyInitial_pullback_image`: initial base changes.
* `DerivedGeometry.tuplePower.isPushout_of_disjoint`: the pushout.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat (IsStronglyInitial altSlice)
open InfinityCat.NerveEdge (obj hom)
open SSet (edgeClass)

noncomputable section

namespace InfinityCat

/-- Equal composites of classes of edges stay equal when the ends of the edges are moved. -/
theorem edgeClass_comp_eq_of_edge_eq {Y : SSet.{u}} {a b c d a' b' c' d' : Y _⦋0⦌}
    {e₁ : Edge a b} {e₂ : Edge b c} {e₃ : Edge a d} {e₄ : Edge d c} {f₁ : Edge a' b'}
    {f₂ : Edge b' c'} {f₃ : Edge a' d'} {f₄ : Edge d' c'}
    (h : edgeClass e₁ ≫ edgeClass e₂ = edgeClass e₃ ≫ edgeClass e₄) (h₁ : e₁.edge = f₁.edge)
    (h₂ : e₂.edge = f₂.edge) (h₃ : e₃.edge = f₃.edge) (h₄ : e₄.edge = f₄.edge) :
    edgeClass f₁ ≫ edgeClass f₂ = edgeClass f₃ ≫ edgeClass f₄ := by
  obtain rfl : a = a' := e₁.src_eq.symm.trans ((congrArg (Y.δ 1) h₁).trans f₁.src_eq)
  obtain rfl : b = b' := e₁.tgt_eq.symm.trans ((congrArg (Y.δ 0) h₁).trans f₁.tgt_eq)
  obtain rfl : c = c' := e₂.tgt_eq.symm.trans ((congrArg (Y.δ 0) h₂).trans f₂.tgt_eq)
  obtain rfl : d = d' := e₃.tgt_eq.symm.trans ((congrArg (Y.δ 0) h₃).trans f₃.tgt_eq)
  rwa [← Edge.ext h₁, ← Edge.ext h₂, ← Edge.ext h₃, ← Edge.ext h₄]

end InfinityCat

namespace DerivedGeometry.tuplePower

/-- A point with affine base changes makes the base changes of corepresented left fibrations
affine. -/
theorem exists_isStronglyInitial_pullback_image {Y X : SSet.{u}} [Quasicategory Y] {z : Y _⦋0⦌}
    (hint : ∀ y : Y _⦋0⦌, ∃ w : (pullback (altSlice.forget (const z : Δ[0] ⟶ Y))
      (altSlice.forget (const y : Δ[0] ⟶ Y)) : SSet.{u}) _⦋0⦌, IsStronglyInitial w)
    {r : X ⟶ Y} (hr : leftFibrations r) {x : X _⦋0⦌} (hx : IsStronglyInitial x) :
    ∃ w : (pullback (altSlice.forget (const z : Δ[0] ⟶ Y)) r : SSet.{u}) _⦋0⦌,
      IsStronglyInitial w := by
  obtain ⟨w, hw⟩ := hint (r.app _ x)
  obtain ⟨v, hv, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _)
    (altSlice.leftFibrations_forget _) hr (InfinityCat.HomInitial.isStronglyInitial_identity _)
    (InfinityCat.HomInitial.isStronglyInitial_identity _)
    (InfinityCat.HomInitial.isStronglyInitial_identity _) hx rfl
    (SSet.yonedaEquiv_const _).symm hw
  exact ⟨v, hv⟩

variable {C : Type (u + 1)} [Category.{u} C] {A U Y : SSet.{u + 1}} [Quasicategory Y] {f : U ⟶ Y}
  {q : Y ⟶ A} {F : A ⟶ nerve C} {c : ∀ S : Index, ((tuplePower f).obj (op S.1)) _⦋0⦌}
  {hA : SSet.Quasicategory A} {hN : SSet.Quasicategory (nerve C : SSet.{u + 1})}
  {G : (nerve C : SSet.{u + 1}) ⟶ A}
  (adj : InfinityCat.Adjunction (C := ⟨A, hA⟩) (D := ⟨nerve C, hN⟩) (InducedCategory.homMk F)
    (InducedCategory.homMk G))
  (hq : leftFibrations q) (hf : leftFibrations f) (hc : ∀ S, IsStronglyInitial (c S))
  (L : nerve SmallIndex.{u} ⟶ Y)
  (hL : ∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
    ((image f).app (op (AsSmall.down.obj S).1)).app _ (c (AsSmall.down.obj S)))
  (hl : ∀ {S T : SmallIndex.{u}} (φ : S ⟶ T),
    ∃ l : Edge (c (AsSmall.down.obj S)) (((tuplePower f).map
        (AsSmall.down.map φ).hom.op).app _ (c (AsSmall.down.obj T))),
      L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
        ((image f).app (op (AsSmall.down.obj S).1)).app _ l.edge)
  {z : Y _⦋0⦌}
  (hint : ∀ y : Y _⦋0⦌, ∃ w : (pullback (altSlice.forget (const z : Δ[0] ⟶ Y))
    (altSlice.forget (const y : Δ[0] ⟶ Y)) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w)
  {B : Type (u + 1)} [Category.{0} B] {ι : (nerve B : SSet.{u + 1}) ⟶ nerve SmallIndex.{u}}
  {e : B ⥤ SmallIndex.{u}}
  (he₀ : ∀ b, ι.app (op ⦋0⦌) (nerveEquiv.symm b) = nerveEquiv.symm (e.obj b))
  (he₁ : ∀ {a b : B} (θ : a ⟶ b),
    ι.app (op ⦋1⦌) (nerve.edgeMk θ).edge = (nerve.edgeMk (e.map θ)).edge)
  {β : (nerve B : SSet.{u + 1}) ⟶ Y} (H : nerve B ⊗ Δ[1] ⟶ Y) (H₀ : ι₀ ≫ H = SSet.const z)
  (H₁ : ι₁ ≫ H = β) (D : nerve B ⊗ Δ[1] ⟶ Y) (D₀ : ι₀ ≫ D = ι ≫ L) (D₁ : ι₁ ≫ D = β)
  (hcop : ∀ (x : (nerve B : SSet.{u + 1}) _⦋0⦌) (y : Y _⦋0⦌)
    (p : hoObj ((SSet.const z : (nerve B : SSet.{u + 1}) ⟶ Y).app _ x) ⟶ hoObj y)
    (p' : hoObj ((ι ≫ L).app _ x) ⟶ hoObj y),
    ∃! t : hoObj (β.app _ x) ⟶ hoObj y,
      edgeClass (InfinityCat.MapEdge.component H H₀ H₁ x) ≫ t = p ∧
        edgeClass (InfinityCat.MapEdge.component D D₀ D₁ x) ≫ t = p')

include adj hq hf hc hL hl hint he₀ he₁ hcop in
/-- **Disjoint index sets give pushouts over the apex.** -/
theorem isPushout_of_disjoint {a a₁ a₂ : B} (θ₁ : a₁ ⟶ a) (θ₂ : a₂ ⟶ a)
    (hcover : ∀ t, (∃ s, (AsSmall.down.map (e.map θ₁)).hom s = t) ∨
      ∃ s, (AsSmall.down.map (e.map θ₂)).hom s = t)
    (h₁ : Function.Injective (AsSmall.down.map (e.map θ₁)).hom)
    (h₂ : Function.Injective (AsSmall.down.map (e.map θ₂)).hom)
    (hmeet : ∀ s s', (AsSmall.down.map (e.map θ₁)).hom s ≠ (AsSmall.down.map (e.map θ₂)).hom s') :
    IsPushout
      (hom (((InfinityCat.MapEdge.component H H₀ H₁ (nerveEquiv.symm a₁)).ofEq
        (const_app_vertex z _) rfl).map (q ≫ F)))
      (hom (((InfinityCat.MapEdge.component H H₀ H₁ (nerveEquiv.symm a₂)).ofEq
        (const_app_vertex z _) rfl).map (q ≫ F)))
      (hom (((nerve.edgeMk θ₁).map β).map (q ≫ F)))
      (hom (((nerve.edgeMk θ₂).map β).map (q ≫ F))) := by
  classical
  let S (b : B) : Index := AsSmall.down.obj (e.obj b)
  let r (b : B) := (image f).app (op (S b).1)
  let g := altSlice.forget (const z : Δ[0] ⟶ Y)
  let zc : (altSlice (const z : Δ[0] ⟶ Y)) _⦋0⦌ :=
    altSlice.coconeVertexOf (p := (SSet.const z : Δ[0] ⟶ Y)) (SSet.const z) z
      (comp_const _ _) (comp_const _ _)
  have hzc : IsStronglyInitial zc := InfinityCat.HomInitial.isStronglyInitial_identity z
  have hgz : g.app _ zc = z := (SSet.yonedaEquiv_const z)
  have hv : ∀ b, (ι ≫ L).app (op ⦋0⦌) (nerveEquiv.symm b) = (r b).app _ (c (S b)) := fun b =>
    (congrArg (L.app _) (he₀ b)).trans (hL (e.obj b))
  -- the empty set has the base as its tuples
  let E : FintypeCat.{0} := FintypeCat.of PEmpty
  have : IsEmpty E := inferInstanceAs (IsEmpty PEmpty)
  have hE := isIso_image_of_isEmpty f E
  let z₁ : E ⟶ (S a₁).1 := FintypeCat.homMk fun x => (x : PEmpty).elim
  let z₂ : E ⟶ (S a₂).1 := FintypeCat.homMk fun x => (x : PEmpty).elim
  have sq₀ := tuplePower.isPullback f z₁ z₂ (AsSmall.down.map (e.map θ₁)).hom
    (AsSmall.down.map (e.map θ₂)).hom (FintypeCat.hom_ext _ _ fun x => (x : PEmpty).elim) hcover
    (fun _ _ h => h₁ h) (fun _ _ h => h₂ h) fun s s' h => absurd h (hmeet s s')
  have sq : IsPullback ((tuplePower f).map (AsSmall.down.map (e.map θ₁)).hom.op)
      ((tuplePower f).map (AsSmall.down.map (e.map θ₂)).hom.op) (r a₁) (r a₂) :=
    sq₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (@asIso _ _ _ _ _ hE) (by simp) (by simp)
      (by rfl) (by rfl)
  obtain ⟨l₁, hl₁⟩ := hl (e.map θ₁)
  obtain ⟨l₂, hl₂⟩ := hl (e.map θ₂)
  let eT := fun b => (InfinityCat.MapEdge.component H H₀ H₁ (nerveEquiv.symm b)).ofEq
    (((const_app_vertex z _).trans hgz.symm)) rfl
  let δT := fun b => (InfinityCat.MapEdge.component D D₀ D₁ (nerveEquiv.symm b)).ofEq (hv b) rfl
  have hcop' : ∀ (b : B) (y : Y _⦋0⦌) (p : hoObj (g.app _ zc) ⟶ hoObj y)
      (p' : hoObj ((r b).app _ (c (S b))) ⟶ hoObj y),
      ∃! t : hoObj (β.app _ (nerveEquiv.symm b)) ⟶ hoObj y,
        edgeClass (eT b) ≫ t = p ∧ edgeClass (δT b) ≫ t = p' := fun b =>
    InfinityCat.existsUnique_of_edge_eq (InfinityCat.MapEdge.component H H₀ H₁ _)
      (InfinityCat.MapEdge.component D D₀ D₁ _) (eT b) (δT b) rfl rfl (hcop _)
  have hlegs : ∀ {a' : B} (θ : a' ⟶ a),
      edgeClass (eT a') ≫ edgeClass ((nerve.edgeMk θ).map β) = edgeClass (eT a) := fun {a'} θ => by
    have h := InfinityCat.edgeClass_comp_eq_of_edge_eq
      (InfinityCat.MapEdge.edgeClass_component_natural H H₀ H₁ (nerve.edgeMk θ)).symm
      (f₁ := eT a') (f₂ := (nerve.edgeMk θ).map β) (f₃ := Edge.id (g.app _ zc)) (f₄ := eT a)
      rfl rfl (by
        refine (InfinityCat.const_app_one z _).trans ?_
        exact ((Edge.id_edge _).trans (congrArg (Y.σ 0) hgz)).symm) rfl
    rw [h, show edgeClass (Edge.id (g.app _ zc)) = 𝟙 _ from
      Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Y) _, Category.id_comp]
  have hedge : ∀ {a' : B} (θ : a' ⟶ a)
      (l : Edge (c (S a')) (((tuplePower f).map (AsSmall.down.map (e.map θ)).hom.op).app _
        (c (S a)))), L.app (op ⦋1⦌) (ComposableArrows.mk₁ (e.map θ)) = (r a').app _ l.edge →
      ((nerve.edgeMk θ).map (ι ≫ L)).edge = (r a').app _ l.edge := fun {a'} θ l h =>
    (congrArg (L.app _) (he₁ θ)).trans h
  have key := InfinityCat.Adjunction.isPushout_of_coproducts adj hq
    (altSlice.leftFibrations_forget _)
    hzc sq (leftFibrations_image hf _) (leftFibrations_image hf _) (hc (S a)) (hc (S a₁))
    (hc (S a₂))
    (exists_isStronglyInitial_pullback_image hint (r := r a) (leftFibrations_image hf _) (hc _))
    (exists_isStronglyInitial_pullback_image hint (leftFibrations_image hf _) (hc _))
    (exists_isStronglyInitial_pullback_image hint (leftFibrations_image hf _) (hc _))
    l₁ l₂ (eT a) (eT a₁) (eT a₂) (δT a) (δT a₁) (δT a₂)
    ((nerve.edgeMk θ₁).map β) ((nerve.edgeMk θ₂).map β) (hlegs θ₁) (hlegs θ₂)
    (InfinityCat.edgeClass_comp_eq_of_edge_eq
      (InfinityCat.MapEdge.edgeClass_component_natural D D₀ D₁ (nerve.edgeMk θ₁)).symm
      (f₁ := δT a₁) (f₂ := (nerve.edgeMk θ₁).map β) (f₃ := l₁.map (r a₁)) (f₄ := δT a)
      rfl rfl (hedge θ₁ l₁ hl₁) rfl :)
    (InfinityCat.edgeClass_comp_eq_of_edge_eq
      (InfinityCat.MapEdge.edgeClass_component_natural D D₀ D₁ (nerve.edgeMk θ₂)).symm
      (f₁ := δT a₂) (f₂ := (nerve.edgeMk θ₂).map β)
      (f₃ := (l₂.map (r a₂)).ofEq rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) (c (S a))).symm)
      (f₄ := δT a)
      rfl rfl (hedge θ₂ l₂ hl₂) rfl :)
    (hcop' a) (hcop' a₁) (hcop' a₂)
  have hleg : ∀ b : B, hom ((eT b).map (q ≫ F)) =
      eqToHom (congrArg (fun y => obj ((q ≫ F).app (op ⦋0⦌) y)) hgz) ≫
        hom (((InfinityCat.MapEdge.component H H₀ H₁ (nerveEquiv.symm b)).ofEq
          (const_app_vertex z _) rfl).map (q ≫ F)) := fun b =>
    (InfinityCat.NerveEdge.hom_congr _ _ (congrArg ((q ≫ F).app _) hgz) rfl rfl).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))
  refine key.of_iso (eqToIso (congrArg (fun y => obj ((q ≫ F).app (op ⦋0⦌) y)) hgz))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (hleg a₁)
  · exact (Category.comp_id _).trans (hleg a₂)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end DerivedGeometry.tuplePower
