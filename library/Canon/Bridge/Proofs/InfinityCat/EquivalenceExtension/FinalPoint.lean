import Canon.Bridge.Proofs.InfinityCat.EquivalenceExtension.SliceTransport
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Fibrewise
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# Colimits on indices with a final point

An index which is a retract of a quasicategory, along a right anodyne section, with a right
anodyne point has colimit cylinders for all diagrams, kept by all maps, and their edge at the
image of the point is an equivalence.  The slice of a quasicategory pulled back along an
equivalence on spaces of maps is such an index.

## Main results

* `SSet.exists_colimitCylinder_of_point`, `SSet.isEquivalenceEdge_leg_of_point`
* `SSet.exists_finalPoint_pullback`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

section Point

variable {T K Z Y : SSet.{u}} (hT : IsTerminal T) (k₀ : T _⦋0⦌)

include hT in
/-- A simplex of a terminal object is the degenerate one. -/
theorem eq_of_isTerminal {m : SimplexCategoryᵒᵖ} (a b : T.obj m) : a = b :=
  yonedaEquiv.symm.injective (hT.hom_ext _ _)

include hT in
/-- A quasicategory with a right anodyne point contracts onto it. -/
theorem exists_contraction_of_point [Quasicategory Z] (p : T ⟶ Z) (hp : rightAnodyne p) :
    ∃ H : Z ⊗ Δ[1] ⟶ Z, ι₀ ≫ H = 𝟙 Z ∧ ι₁ ≫ H = const (p.app _ k₀) ∧
      H.app (op ⦋1⦌) (Z.σ 0 (p.app _ k₀), stdSimplex.objMk₁ 1) = Z.σ 0 (p.app _ k₀) := by
  let z := p.app _ k₀
  have hpz : p = toPt_o T ≫ yonedaEquiv.symm z := SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun a ↦ by
      refine (congrArg (p.app m) (eq_of_isTerminal hT a
        (T.map (stdSimplex.objEquiv ((toPt_o T).app m a)).op k₀))).trans ?_
      exact NatTrans.naturality_apply p _ k₀
  have sq : CommSq (toPt_o T ≫ overVertex.idAt z) p (overVertex.forget z) (𝟙 Z) := ⟨by
    rw [Category.assoc, overVertex.idAt_forget, Category.comp_id, ← hpz]⟩
  have := hp _ (show rightFibrations_o (overVertex.forget z) from
    isRightFibration_overVertex_forget z)
  obtain ⟨⟨L⟩⟩ := this.sq_hasLift sq
  let H : Z ⊗ Δ[1] ⟶ Z := L.l ▷ Δ[1] ≫ overVertex.collapse z ≫ overVertex.forget z
  have hzero : ∀ {m : SimplexCategoryᵒᵖ} (a : Z.obj m),
      (overVertex.collapse z).app m (L.l.app m a,
        stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋1⦌ 0)) = L.l.app m a := by
    intro m a
    refine Subtype.ext ?_
    show Z.map _ (L.l.app m a).1 = (L.l.app m a).1
    refine (congrArg (fun g ↦ Z.map (Quiver.Hom.op g) (L.l.app m a).1) ?_).trans
      (Z.map_id_apply _ _)
    ext i : 3
    induction i using Fin.lastCases with
    | last => exact overVertex.collapseExtend_last _
    | cast i =>
      refine (overVertex.collapseExtend_castSucc _ i).trans ?_
      exact if_pos rfl
  refine ⟨H, SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_,
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_, ?_⟩
  · show (overVertex.forget z).app m ((overVertex.collapse z).app m (L.l.app m a,
      stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋1⦌ 0))) = a
    rw [hzero]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app L.fac_right m) a
  · refine (congrArg ((overVertex.forget z).app m) (overVertex.collapse_app_one z (L.l.app m a)
      (stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋1⦌ 1)) fun _ ↦ rfl)).trans ?_
    rw [NatTrans.naturality_apply, overVertex.forget_idVertex]
    exact congrArg (fun g ↦ Z.map g z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  · have hl : L.l.app (op ⦋1⦌) (Z.σ 0 z) =
        (overVertex z).map (SimplexCategory.σ 0).op (overVertex.idVertex z) := by
      refine (NatTrans.naturality_apply L.l _ z).trans (congrArg _ ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app L.fac_left _) k₀).trans ?_
      show (overVertex z).map (stdSimplex.objEquiv ((toPt_o T).app _ k₀)).op _ = _
      rw [SimplexCategory.isTerminalZero.hom_ext (stdSimplex.objEquiv ((toPt_o T).app _ k₀)) (𝟙 _)]
      exact (overVertex z).map_id_apply _ _
    show (overVertex.forget z).app _ ((overVertex.collapse z).app _
      (L.l.app _ (Z.σ 0 z), stdSimplex.objMk₁ 1)) = Z.σ 0 z
    rw [hl]
    show Z.map _ (Z.map _ (Z.map _ (Z.map (SimplexCategory.σ 0).op z))) = Z.map _ z
    simp only [← Functor.map_comp_apply]
    exact congrArg (fun g ↦ Z.map g z) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))

variable [Quasicategory Z] [Quasicategory Y] (p : T ⟶ Z) (hp : rightAnodyne p) (t : K ⟶ Z)
  (ht : rightAnodyne t) (q : Z ⟶ K) (htq : t ≫ q = 𝟙 K)

include hT k₀ hp ht htq in
omit [Quasicategory Y] in
/-- Diagrams on such an index have colimit cylinders, kept by every map. -/
theorem exists_colimitCylinder_of_point (d : K ⟶ Y) :
    ∃ (k : K ⊗ Δ[1] ⟶ Y) (z : Y _⦋0⦌), ι₀ ≫ k = d ∧
      ∀ {Y' : SSet.{u}} [Quasicategory Y'] (g : Y ⟶ Y'),
        IsColimitCylinder (k ≫ g) (g.app _ z) := by
  obtain ⟨H, H₀, H₁, He⟩ := exists_contraction_of_point hT k₀ p hp
  have : Mono t := rightAnodyne_le_monomorphisms _ ht
  have : Mono p := rightAnodyne_le_monomorphisms _ hp
  let z := p.app _ k₀
  let k' : Z ⊗ Δ[1] ⟶ Y := H ≫ q ≫ d
  have h₀ : ι₀ ≫ t ▷ Δ[1] ≫ k' = d := by
    rw [ι₀_comp_assoc, reassoc_of% H₀, reassoc_of% htq]
  refine ⟨t ▷ Δ[1] ≫ k', (q ≫ d).app _ z, h₀, fun {Y'} _ g ↦ ?_⟩
  have h₁ : ι₁ ≫ k' ≫ g = const ((q ≫ d ≫ g).app _ z) := by
    simp only [k', Category.assoc]
    rw [reassoc_of% H₁, const_comp]
  rw [Category.assoc]
  refine (IsColimitCylinder.precomp_iff_rightAnodyne h₁ t ht).2
    ((IsColimitCylinder.precomp_iff_rightAnodyne h₁ p hp).1 ?_)
  let C : Homotopy (ι₀ ≫ p ▷ Δ[1] ≫ k' ≫ g) (const ((q ≫ d ≫ g).app _ z)) :=
    Homotopy.ofCylinder _ rfl (by rw [ι₁_comp_assoc, h₁, comp_const])
  refine ⟨_, C, rfl, isColimitCocone_ofHomotopy_of_isTerminal hT C k₀ ?_⟩
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (Y'.σ 0 ((q ≫ d ≫ g).app _ z))) ?_
    (isEquivalenceEdge_σ _)
  show Y'.σ 0 _ = g.app _ (d.app _ (q.app _ (H.app _ (p.app _ (T.σ 0 k₀), stdSimplex.objMk₁ 1))))
  rw [σ_naturality_apply p, He]
  simp only [σ_naturality_apply]
  rfl

include hT k₀ hp ht htq in
omit [Quasicategory Z] in
/-- The edge of a colimit cylinder on such an index at the image of the point is an
equivalence. -/
theorem isEquivalenceEdge_leg_of_point {k : K ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : IsColimitCylinder k z) :
    IsEquivalenceEdge_o (Edge.mk' (leg k (q.app _ (p.app _ k₀)))) := by
  have : Mono t := rightAnodyne_le_monomorphisms _ ht
  have : Mono p := rightAnodyne_le_monomorphisms _ hp
  have hone : ι₁ ≫ k = const z := by
    obtain ⟨F, H, rfl, -⟩ := hk
    exact H.h₁
  have h₁ : ι₁ ≫ q ▷ Δ[1] ≫ k = const z := by rw [ι₁_comp_assoc, hone, comp_const]
  have hq : IsColimitCylinder (q ▷ Δ[1] ≫ k) z :=
    (IsColimitCylinder.precomp_iff_rightAnodyne h₁ t ht).1 (by
      rwa [← comp_whiskerRight_assoc, htq, id_whiskerRight, Category.id_comp])
  have h := ((IsColimitCylinder.precomp_iff_rightAnodyne h₁ p hp).2
    hq).isEquivalenceEdge_leg_of_isTerminal hT k₀
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ h
  refine congrArg (k.app _) (Prod.ext ?_ rfl)
  show q.app _ (p.app _ (T.σ 0 k₀)) = K.σ 0 (q.app _ (p.app _ k₀))
  rw [σ_naturality_apply, σ_naturality_apply]

end Point

namespace baseChange

/-- The fibre of a pullback maps to that over the image of the vertex. -/
def fibreToBase {L B E : SSet.{u}} (f : L ⟶ B) (g : E ⟶ B) (x : (Δ[0] : SSet.{u}) ⟶ L) :
    (vertexFibre ((complex f g).ι ≫ snd _ _) x : SSet.{u}) ⟶
      (vertexFibre g (x ≫ f) : SSet.{u}) :=
  Subcomplex.lift ((vertexFibre ((complex f g).ι ≫ snd _ _) x).ι ≫ (complex f g).ι ≫ fst _ _) (by
    rintro m - ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := z.2
    exact ⟨c, (congrArg (f.app m) hc).trans z.1.2.symm⟩)

/-- The fibres of a pullback are those of the map pulled back. -/
instance isIso_fibreToBase {L B E : SSet.{u}} (f : L ⟶ B) (g : E ⟶ B)
    (x : (Δ[0] : SSet.{u}) ⟶ L) : IsIso (fibreToBase f g x) :=
  have : ∀ m, IsIso ((fibreToBase f g x).app m) := fun m ↦ (isIso_iff_bijective _).2
    ⟨fun ⟨⟨⟨σ, l⟩, hl⟩, c, hc⟩ ⟨⟨⟨σ', l'⟩, hl'⟩, c', hc'⟩ h ↦ by
      obtain rfl : σ = σ' := congrArg Subtype.val h
      obtain rfl : l = l' :=
        hc.symm.trans ((congrArg (x.app m) (eq_of_stdSimplex_zero c c')).trans hc')
      rfl, fun ⟨σ, c, hc⟩ ↦ ⟨⟨⟨(σ, x.app m c), hc.symm⟩, c, rfl⟩, rfl⟩⟩
  NatIso.isIso_of_isIso_app _

end baseChange

variable {L B : SSet.{u}} [Quasicategory L] [Quasicategory B] {f : L ⟶ B}

/-- The slice of a quasicategory over a vertex equivalent to the image of `a`, pulled back along
an equivalence on spaces of maps, has a final point at the equivalence. -/
theorem exists_finalPoint_pullback (hf : IsHomEquivalence f) (a : L _⦋0⦌) {b : B _⦋0⦌}
    (e : Edge (f.app _ a) b) (he : IsEquivalenceEdge_o e) :
    ∃ (Z : SSet.{u}) (t : (baseChange.complex f (overVertex.forget b) : SSet.{u}) ⟶ Z)
      (q : Z ⟶ (baseChange.complex f (overVertex.forget b) : SSet.{u})) (p : (Δ[0] : SSet.{u}) ⟶ Z),
      Quasicategory Z ∧ rightAnodyne t ∧ rightAnodyne p ∧ t ≫ q = 𝟙 _ ∧
        (q.app _ (yonedaEquiv p)).1 = (overVertex.ofEdge e, a) := by
  obtain ⟨ψ, hψ, hψe, hw⟩ := overVertex.exists_transport e he
  let K := baseChange.complex f (overVertex.forget b)
  let θ : overVertex a ⟶ (K : SSet.{u}) :=
    Subcomplex.lift (lift (overVertex.mapTo f a ≫ ψ) (overVertex.forget a)) (by
      rintro m - ⟨σ, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hψ m) _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (overVertex.mapTo_forget f a) m) σ))
  let π : (K : SSet.{u}) ⟶ L := K.ι ≫ snd _ _
  have hπ : IsRightFibration_o π :=
    (isRightFibration_overVertex_forget b).of_isPullback
      (baseChange.isPullback f (overVertex.forget b)).flip
  have hθπ : θ ≫ π = overVertex.forget a := rfl
  have hfib : ∀ x, Canon.IsWeakEquivalence ((vertexFibre π x).fromPreimage θ) := by
    intro x
    refine (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_isIso (baseChange.fibreToBase f (overVertex.forget b) x))).1 ?_
    refine (congrArg Canon.IsWeakEquivalence ?_).mpr ((hf x a).comp (hw (x ≫ f)))
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext rfl
  obtain ⟨Z₀, i₀, q₀, t₀, hi₀, ht₀, hiq₀, htq₀⟩ := exists_finalFactorisation_over hπ θ
    (isWeakEquivalence_baseChange_fibrewise hπ θ
      (hθπ ▸ isRightFibration_overVertex_forget a) hfib)
  -- make the index right fibred over the slice
  obtain ⟨Z, j, q, -, hj, hq, hjq⟩ := exists_rightAnodyne_comp_isRightFibration q₀
  let i := i₀ ≫ j
  let t := t₀ ≫ j
  have hi : rightAnodyne i := rightAnodyne.comp_mem _ _ hi₀ hj
  have ht : rightAnodyne t := rightAnodyne.comp_mem _ _ ht₀ hj
  have hiq : i ≫ q = θ := by rw [Category.assoc, hjq, hiq₀]
  have htq : t ≫ q = 𝟙 _ := by rw [Category.assoc, hjq, htq₀]
  have : InnerFibration (q ≫ π) := (hq.comp hπ).innerFibration
  refine ⟨Z, t, q, overVertex.idAt a ≫ i, quasicategory_of_innerFibration (q ≫ π), ht,
    rightAnodyne.comp_mem _ _ (overVertex.rightAnodyne_idAt a) hi, htq, ?_⟩
  · have h : q.app _ (i.app _ (overVertex.idVertex a)) = θ.app _ (overVertex.idVertex a) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hiq _) (overVertex.idVertex a)
    rw [yonedaEquiv_comp, overVertex.idAt, Equiv.apply_symm_apply, h]
    refine Prod.ext ?_ (overVertex.forget_idVertex a)
    refine (congrArg (ψ.app _) ?_).trans hψe
    refine Subtype.ext ?_
    exact NatTrans.naturality_apply f (SimplexCategory.σ 0).op a

end SSet
