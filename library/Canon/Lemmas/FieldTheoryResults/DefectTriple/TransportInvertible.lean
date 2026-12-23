/-
Transports that invert an edge of a fibre, and coCartesian edges detected by transports.
-/
import Canon.Lemmas.InfinityCat.AssociatedInvertible
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.FreeModuleArrowsRestriction
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# CoCartesian edges detected by transports

In a coCartesian fibration over the nerve of a category, transport along an arrow inverts an edge
of the fibre as soon as the composite with one coCartesian edge over the arrow is coCartesian.  So
when transports along a family of arrows out of the target of an edge are jointly an equivalence,
the edge is coCartesian as soon as its composites with coCartesian edges over the family are
(compare Lurie, *Higher algebra*, Remark 2.1.2.19).

## Main results

* `FieldTheoryResults.DefectTriple.isInvertibleEdge_transport_of_comp`: the inverted edge.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_of_transports`: the detection.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} [Quasicategory X] {p : X ⟶ nerve D}

/-- The second factor of a coCartesian composite whose first factor is coCartesian is
coCartesian. -/
theorem isCoCartesianEdge_of_comp_left (hp : InnerFibration p) {a b c : X _⦋0⦌} {e : Edge a b}
    {r : Edge b c} {k : Edge a c} (h : HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk r.toTruncated = HomotopyCategory.homMk k.toTruncated)
    (he : IsCoCartesianEdge p e.edge) (hk : IsCoCartesianEdge p k.edge) :
    IsCoCartesianEdge p r.edge := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e r k).2 h
  have := IsCoCartesianEdge.second_of_triangle hp t.simplex (t.d₂.symm ▸ he) (t.d₁.symm ▸ hk)
  rwa [t.d₀] at this

/-- **A transport inverts an edge with coCartesian composite.** -/
theorem isInvertibleEdge_transport_of_comp (hp : InnerFibration p) {s t : (nerve D) _⦋0⦌}
    {f : Edge s t} {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    {x y : (fibre p s : SSet.{u}) _⦋0⦌} (L : Edge x y) {c : X _⦋0⦌} {e : Edge y.1 c}
    {g : Edge x.1 c} (he : IsCoCartesianEdge p e.edge) (pe : p.app _ e.edge = f.edge)
    (hg : HomotopyCategory.homMk (L.map (fibre p s).ι).toTruncated ≫
      HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk g.toTruncated)
    (hgc : IsCoCartesianEdge p g.edge) :
    (fibre p t : SSet.{u}).IsInvertibleEdge (F.app _ L.edge) := by
  obtain ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩ := hF
  have hov : ∀ k, p.app _ (component H H₀ H₁ k).edge = f.edge := fun k =>
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.assoc, hH]; exact component_snd_yonedaEquiv_symm _ k)
  let L₁ := L.map (F ≫ (fibre p t).ι)
  obtain ⟨-, w, -, hw, hwi⟩ := he.exists_comparison (e₁ := component H H₀ H₁ y) (hHc y)
    (pe.trans (hov y).symm)
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk w.toTruncated)
  have hdc : IsCoCartesianEdge p d.edge :=
    IsCoCartesianEdge.comp_of_homMk_eq hp hd.symm hgc
      (isCoCartesianEdge_of_isInvertibleEdge hp w ((SSet.isInvertibleEdge_iff_isIso_homMk w).2 hwi))
  have hsq := homMk_component_square H H₀ H₁ L
  have hL₁ : IsCoCartesianEdge p L₁.edge := by
    refine isCoCartesianEdge_of_comp_left hp (e := component H H₀ H₁ x) (k := d) ?_ (hHc x) hdc
    exact hsq.trans ((congrArg (_ ≫ ·) hw.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans hd.symm)))
  have hdeg : p.app _ L₁.edge = (nerve D).σ 0 t := by
    simp only [L₁, Edge.map_edge]
    rw [← NatTrans.comp_app_apply, Category.assoc, fibre_ι_comp, comp_const, const_app_one]
  obtain ⟨I⟩ := hL₁.invStruct_of_degenerate hdeg
  obtain ⟨e', he', hei⟩ := exists_invertible_fibre_edge (q := p) (s := t) (f := L₁)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' L₁.edge) rfl
      (CoreKan.isInvertibleEdge_of_invStruct I)) hdeg
  rw [show F.app _ L.edge = e' from Subtype.ext he'.symm]
  exact (isInvertibleEdge_iff_edge _).1 hei

/-- **CoCartesian edges are detected by transports** that are jointly an equivalence. -/
theorem isCoCartesianEdge_of_transports (hp : IsCoCartesianFibration p) {ι : Type u}
    {t : ι → (nerve D) _⦋0⦌} {a a' : X _⦋0⦌} (l : Edge a a')
    (φ : ∀ c, Edge (p.app _ a') (t c))
    (F : ∀ c, (fibre p (p.app _ a') : SSet.{u}) ⟶ fibre p (t c))
    (hF : ∀ c, IsAssociatedFunctor p (φ c) (F c)) (heq : IsEquivalence (Pi.lift F))
    (h : ∀ c, ∃ (b : X _⦋0⦌) (e : Edge a' b) (k : Edge a b),
      IsCoCartesianEdge p e.edge ∧ p.app _ e.edge = (φ c).edge ∧
        IsCoCartesianEdge p k.edge ∧ HomotopyCategory.homMk l.toTruncated ≫
          HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk k.toTruncated) :
    IsCoCartesianEdge p l.edge := by
  have := hp.1
  obtain ⟨e₀, he₀, hpe₀, he₀c⟩ := hp.2 a (p.app _ l.edge)
    (by rw [← δ_naturality_apply, l.src_eq])
  let E₀ : Edge a (X.δ 0 e₀) := Edge.mk e₀ he₀ rfl
  have hm : p.app _ (X.δ 0 e₀) = p.app _ a' := by
    rw [δ_naturality_apply, hpe₀, ← δ_naturality_apply, l.tgt_eq]
  have hab : arrowBelow p E₀ ≫ eqToHom (congrArg nerveEquiv hm) = arrowBelow p l := by
    obtain ⟨_, hφ⟩ := homEquiv_comp_eqToHom (E₀.map p) (l.map p) hpe₀
    exact hφ
  obtain ⟨r, hr, ⟨T⟩⟩ := he₀c.exists_comp_eq (e := E₀) l _ hab
  have hT := HomotopyCategory.homMk_comp_homMk T.toTruncated
  have hr' : p.app _ r.edge = (nerve D).σ 0 (p.app _ a') := by
    have key : ∀ {v w : (nerve D) _⦋0⦌} (hvw : v = w) (f : Edge v w),
        nerve.homEquiv f = eqToHom (congrArg nerveEquiv hvw) → f.edge = (nerve D).σ 0 w := by
      rintro v _ rfl f hf
      exact congrArg Edge.edge
        (nerve.homEquiv.injective (hf.trans (nerve.homEquiv_id v).symm) : f = Edge.id v)
    exact key hm (r.map p) hr
  let x : (fibre p (p.app _ a') : SSet.{u}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff p _ _).2 hm⟩
  let y : (fibre p (p.app _ a') : SSet.{u}) _⦋0⦌ := ⟨a', (vertex_mem_fibre_iff p _ _).2 rfl⟩
  let L : Edge x y := Edge.mk ⟨r.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hr'⟩
    (Subtype.ext r.src_eq) (Subtype.ext r.tgt_eq)
  have := fun c => quasicategory_fibre p (t c)
  have hP : Quasicategory (∏ᶜ fun c => (fibre p (t c) : SSet.{u})) := heq.2.1
  have hQ : Quasicategory (fibre p (p.app _ a') : SSet.{u}) := heq.1
  have hc : ∀ c, IsInvertibleEdge ((L.map (Pi.lift F)).map
      (Pi.π (fun c => (fibre p (t c) : SSet.{u})) c)) := fun c => by
    obtain ⟨b, e, k, he, hpe, hk, hlek⟩ := h c
    obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk e.toTruncated)
    have hgc : IsCoCartesianEdge p g.edge := isCoCartesianEdge_of_comp_left hp.1 (e := E₀)
      (k := k) (by rw [hg, ← Category.assoc, hT, hlek]) he₀c hk
    have := isInvertibleEdge_transport_of_comp hp.1 (hF c) L he hpe hg.symm hgc
    refine isInvertibleEdge_of_edge_eq ?_
      ((isInvertibleEdge_iff_edge (Edge.mk' ((F c).app _ L.edge))).2 this)
    rw [Edge.map_edge, Edge.map_edge, Edge.mk'_edge, ← NatTrans.comp_app_apply, Pi.lift_π]
  have := (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_pi _ hc)
  have := heq.isIso_homMk_of_map L
  have hri : IsInvertibleEdge r :=
    isInvertibleEdge_of_edge_eq (f := L.map (fibre p (p.app _ a')).ι) rfl
      ((isInvertibleEdge_iff_isIso_class _).2 (isIso_homMk_map (fibre p (p.app _ a')).ι L))
  exact IsCoCartesianEdge.comp_of_homMk_eq hp.1 hT he₀c
    (isCoCartesianEdge_of_isInvertibleEdge hp.1 r ((isInvertibleEdge_iff_edge r).1 hri))

end FieldTheoryResults.DefectTriple

end
