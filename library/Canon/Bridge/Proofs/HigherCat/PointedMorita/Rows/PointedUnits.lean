/-
Empty tensor products are initial in every fibre of a pointed row.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Fibres
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Under
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.EquivalenceStronglyInitial
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Bridge.Proofs.InfinityCat.Segal.FibreInvertible
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts

/-!
# Empty tensor products in a symmetric monoidal infinity-category with initial unit

If some unit object of a symmetric monoidal infinity-category is strongly initial among the
objects over one point, the target of every coCartesian edge over the map from no points to `k`
points is strongly initial in the fibre over `k` points.

## Main results

* `InfinityCat.isStronglyInitial_of_coCartesian_pt_zero`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {V : SSet.{u}}

/-- CoCartesian edges with the same source over the same edge have targets joined by an
invertible edge of the fibre. -/
theorem exists_fibre_invertible_of_coCartesian {q : V ⟶ nerve D} (hq : IsCoCartesianFibration q)
    {c c' : V _⦋1⦌} (hc : IsCoCartesianEdge q c) (hc' : IsCoCartesianEdge q c')
    (hs : V.δ 1 c' = V.δ 1 c) (hb : q.app _ c' = q.app _ c) {s : (nerve D) _⦋0⦌}
    {y y' : (fibre q s : SSet.{u}) _⦋0⦌} (hy : y.1 = V.δ 0 c) (hy' : y'.1 = V.δ 0 c') :
    ∃ e : Edge y y', IsInvertibleEdge e := by
  have hbase : (nerve D).δ 0 (q.app _ c) = s := by
    rw [← δ_naturality_apply, ← hy]
    exact (vertex_mem_fibre_iff q s y.1).1 y.2
  obtain ⟨t, ht₂, ht₁, ht⟩ := hc.exists_two_simplex c' hs ((nerve D).σ 1 (q.app _ c))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hb.symm)
  have hv : IsCoCartesianEdge q (V.δ 0 t) :=
    IsCoCartesianEdge.of_triangle hq.1 t (ht₂.symm ▸ hc) (ht₁.symm ▸ hc')
  have hv₀ : q.app _ (V.δ 0 t) = (nerve D).σ 0 s := by
    rw [δ_naturality_apply, ht]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg ((nerve D).σ 0) hbase)
  let v : (fibre q s : SSet.{u}) _⦋1⦌ := ⟨V.δ 0 t, by
    show q.app _ (V.δ 0 t) ∈ (Subcomplex.ofSimplex s).obj _
    rw [hv₀]
    exact (Subcomplex.ofSimplex s).map _ (Subcomplex.mem_ofSimplex_obj s)⟩
  let e : Edge y y' := Edge.mk v
    (Subtype.ext (hy ▸ ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t).symm.trans
      (congrArg (V.δ 0) ht₂))))
    (Subtype.ext (((δ_comp_δ_self_apply (i := (0 : Fin 2)) t).trans
      ((congrArg (V.δ 0) ht₁).trans hy'.symm))))
  exact ⟨e, isInvertibleEdge_of_edge_eq (f := Edge.mk' v) rfl
    (hq.isInvertibleEdge_fibre v hv)⟩

variable {q : V ⟶ NFin.{u}}

/-- Two objects over no points are joined by a coCartesian edge over the degenerate one. -/
theorem exists_coCartesian_pt_zero [hq : IsSymmetricMonoidal q]
    (z s : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge s z, IsCoCartesianEdge q e.edge.1 := by
  obtain ⟨hqf, hseg⟩ := hq
  obtain ⟨F, -, hA, -, G, ⟨H, hH₀, hH₁, hH⟩, -⟩ := hseg 0
  have := hA
  let E : ∀ w, Edge ((ι₀ ≫ H).app _ w) ((ι₁ ≫ H).app _ w) := fun w =>
    Edge.mk (SSet.yonedaEquiv (lift (const w) (𝟙 Δ[1]) ≫ H)) (δ_one_component H w)
      (δ_zero_component H w)
  have hw : (ι₁ ≫ H).app _ s = (ι₁ ≫ H).app _ z := by
    rw [hH₁]
    refine congrArg (fun y => G.app _ y) (SSet.yonedaEquiv.symm.injective ?_)
    exact Pi.hom_ext _ _ fun i => i.elim0
  have hEz : IsInvertibleEdge (E z) := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH z)
  have hEs : IsInvertibleEdge (E s) := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH s)
  obtain ⟨Iz⟩ := (isInvertibleEdge_iff_isEquivalenceEdge _).1 hEz
  let e₁ : Edge s ((ι₁ ≫ H).app _ z) := (E s).ofEq (congrArg (fun φ => φ.app _ s) hH₀) hw
  let e₂ : Edge ((ι₁ ≫ H).app _ z) z :=
    Iz.inv.ofEq rfl (congrArg (fun φ => φ.app _ z) hH₀)
  obtain ⟨g₀, hg⟩ := Truncated.HomotopyCategory₂.homMk_surjective
    (Truncated.HomotopyCategory₂.homMk e₁.toTruncated ≫
      Truncated.HomotopyCategory₂.homMk e₂.toTruncated)
  let g : Edge s z := .ofTruncated g₀
  let k : Edge.CompStruct e₁ e₂ g := .ofTruncated (.ofHomotopyCategory₂Fac hg.symm)
  refine ⟨g, ?_⟩
  have hc : ∀ {x y : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → IsCoCartesianEdge q e.edge.1 := fun e he =>
    isCoCartesianEdge_of_isEquivalenceEdge hqf.1
      (SSet.isEquivalenceEdge_of_edge_eq (e := e.map (fibre q (NFin.pt 0)).ι) rfl
        (((isInvertibleEdge_iff_isEquivalenceEdge _).1 he).map fun I => I.map _))
  have hIz : IsInvertibleEdge Iz.inv :=
    (isInvertibleEdge_iff_isEquivalenceEdge _).2 ⟨⟨E z, Iz.invHomId, Iz.homInvId⟩⟩
  have := IsCoCartesianEdge.comp_triangle hqf.1 k.simplex.1
    (by
      rw [show V.δ 2 k.simplex.1 = e₁.edge.1 from congrArg Subtype.val k.d₂]
      exact hc e₁ (isInvertibleEdge_of_edge_eq (f := E s) rfl hEs))
    (by
      rw [show V.δ 0 k.simplex.1 = e₂.edge.1 from congrArg Subtype.val k.d₀]
      exact hc e₂ (isInvertibleEdge_of_edge_eq (f := Iz.inv) rfl hIz))
  rw [show V.δ 1 k.simplex.1 = g.edge.1 from congrArg Subtype.val k.d₁] at this
  exact this

/-- Two edges out of the object with no points with equal ends agree. -/
theorem edge_ext_pt_zero {f g : NFin.{u} _⦋1⦌} (hf : NFin.{u}.δ 1 f = NFin.pt 0)
    (hg : NFin.{u}.δ 1 g = NFin.pt 0) (h : NFin.{u}.δ 0 f = NFin.{u}.δ 0 g) : f = g := by
  have hp : apexHom 0 = SimplexCategory.δ (1 : Fin 2) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c; rfl))
  exact nerve_ext_of_subsingleton (c := NFin.pt.{u} 0) subsingleton_pt_zero_hom
    (hp ▸ hf) (hp ▸ hg) h

/-- An edge over the map from no points, after a projection to one point, is one over it. -/
theorem app_δ_one_eq_fold_zero {k : ℕ} {t : V _⦋2⦌}
    (h₂ : NFin.{u}.δ 1 (q.app _ (V.δ 2 t)) = NFin.pt 0) {i : Fin k}
    (h₀ : q.app _ (V.δ 0 t) = (NFin.rho k i).edge) :
    q.app _ (V.δ 1 t) = (NFin.fold 0).edge := by
  refine edge_ext_pt_zero ?_ (NFin.fold 0).src_eq ?_
  · refine (δ_naturality_apply q 1 (V.δ 1 t)).symm.trans ?_
    refine (congrArg (q.app _) (δ_comp_δ_self_apply (i := (1 : Fin 2)) t)).trans ?_
    exact (δ_naturality_apply q 1 (V.δ 2 t)).trans h₂
  · refine (δ_naturality_apply q 0 (V.δ 1 t)).symm.trans ?_
    refine (congrArg (q.app _) (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).symm).trans ?_
    exact (δ_naturality_apply q 0 (V.δ 0 t)).trans ((congrArg (NFin.{u}.δ 0) h₀).trans
      ((NFin.rho k i).tgt_eq.trans (NFin.fold 0).tgt_eq.symm))

/-- If some unit object is strongly initial, the target of a coCartesian edge over the map from
no points to `k` points is strongly initial in the fibre over `k` points. -/
theorem isStronglyInitial_of_coCartesian_pt_zero [hq : IsSymmetricMonoidal q] {e₀ : V _⦋1⦌}
    {x : (underlying q : SSet.{u}) _⦋0⦌} (he₀ : q.app _ e₀ = (NFin.fold 0).edge)
    (hce₀ : IsCoCartesianEdge q e₀) (hx₀ : V.δ 0 e₀ = x.1) (hx : IsStronglyInitial x) {k : ℕ}
    {f : V _⦋1⦌} (hf : IsCoCartesianEdge q f) (hf₁ : q.app _ (V.δ 1 f) = NFin.pt 0)
    (y : (fibre q (NFin.pt k) : SSet.{u}) _⦋0⦌) (hy : y.1 = V.δ 0 f) : IsStronglyInitial y := by
  have hqf := hq.1
  have := hqf.1
  obtain ⟨F, hF, hequiv⟩ := hq.segal k
  refine isStronglyInitial_of_isEquivalence hequiv (IsStronglyInitial.piMk fun i => ?_)
  refine (congrArg (fun φ : (fibre q (NFin.pt k) : SSet.{u}) ⟶ fibre q (NFin.pt 1) =>
    φ.app _ y) (Pi.lift_π F i)).symm ▸ ?_
  obtain ⟨h, ⟨hh, hhc⟩, hh₀, hh₁⟩ := hF i
  let r : V _⦋1⦌ := SSet.yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ h)
  have hr₁ : V.δ 1 r = V.δ 0 f :=
    (δ_one_component h y).trans ((congrArg (fun φ => φ.app _ y) hh₀).trans hy)
  have hr₀ : V.δ 0 r = ((F i).app _ y).1 :=
    (δ_zero_component h y).trans (congrArg (fun φ => φ.app _ y) hh₁)
  have hrb : q.app _ r = (NFin.rho k i).edge := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hh, ← Category.assoc, lift_snd,
      Category.id_comp, Equiv.apply_symm_apply]
  -- the composite lies over the map to one point
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let f' : Edge (V.δ 1 f) (V.δ 0 f) := Edge.mk' f
  let r' : Edge (V.δ 0 f) (V.δ 0 r) := Edge.mk r hr₁ rfl
  obtain ⟨g₀, hg⟩ := Truncated.HomotopyCategory₂.homMk_surjective
    (Truncated.HomotopyCategory₂.homMk f'.toTruncated ≫
      Truncated.HomotopyCategory₂.homMk r'.toTruncated)
  let T : Edge.CompStruct f' r' (.ofTruncated g₀) := .ofTruncated (.ofHomotopyCategory₂Fac hg.symm)
  have hTc : IsCoCartesianEdge q (V.δ 1 T.simplex) :=
    IsCoCartesianEdge.comp_triangle hqf.1 _ (by rw [T.d₂]; exact hf)
      (by rw [T.d₀]; exact hhc y)
  have hTb : q.app _ (V.δ 1 T.simplex) = (NFin.fold 0).edge := by
    refine app_δ_one_eq_fold_zero ?_ (i := i) (by rw [T.d₀]; exact hrb)
    rw [T.d₂, ← δ_naturality_apply]
    exact hf₁
  -- after a coCartesian edge from the source of the unit edge
  have hs₀ : q.app _ (V.δ 1 e₀) = NFin.pt 0 := by
    rw [δ_naturality_apply, he₀]
    exact (NFin.fold 0).src_eq
  let s : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨V.δ 1 e₀, (vertex_mem_fibre_iff _ _ _).2 hs₀⟩
  let z : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨V.δ 1 f, (vertex_mem_fibre_iff _ _ _).2 hf₁⟩
  obtain ⟨d, hd⟩ := exists_coCartesian_pt_zero z s
  let d' : Edge (V.δ 1 e₀) (V.δ 1 f) := d.map (fibre q (NFin.pt 0)).ι
  let g' : Edge (V.δ 1 f) (V.δ 0 r) := .ofTruncated g₀
  obtain ⟨l₀, hl⟩ := Truncated.HomotopyCategory₂.homMk_surjective
    (Truncated.HomotopyCategory₂.homMk d'.toTruncated ≫
      Truncated.HomotopyCategory₂.homMk g'.toTruncated)
  let L : Edge.CompStruct d' g' (.ofTruncated l₀) := .ofTruncated (.ofHomotopyCategory₂Fac hl.symm)
  have hLc : IsCoCartesianEdge q (V.δ 1 L.simplex) :=
    IsCoCartesianEdge.comp_triangle hqf.1 _ (by rw [L.d₂]; exact hd)
      (by rw [L.d₀, ← T.d₁]; exact hTc)
  have hLs : V.δ 1 (V.δ 1 L.simplex) = V.δ 1 e₀ := by
    rw [L.d₁]
    exact Edge.src_eq _
  have hLb : q.app _ (V.δ 1 L.simplex) = q.app _ e₀ := by
    refine (edge_ext_pt_zero ?_ (NFin.fold 0).src_eq ?_).trans he₀.symm
    · rw [← δ_naturality_apply, hLs]
      exact hs₀
    · rw [← δ_naturality_apply, L.d₁, Edge.tgt_eq, hr₀, (NFin.fold 0).tgt_eq]
      exact (vertex_mem_fibre_iff q _ _).1 ((F i).app _ y).2
  obtain ⟨e, he⟩ := exists_fibre_invertible_of_coCartesian (q := q) hqf hce₀ hLc hLs hLb
    (y := x) (y' := (F i).app _ y) hx₀.symm (by rw [L.d₁, Edge.tgt_eq, hr₀])
  have : InnerFibration q := hqf.1
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨I⟩ := (@isInvertibleEdge_iff_isEquivalenceEdge _ this _ _ e).1 he
  exact @IsStronglyInitial.of_invStruct _ this _ _ hx _ I

end InfinityCat
