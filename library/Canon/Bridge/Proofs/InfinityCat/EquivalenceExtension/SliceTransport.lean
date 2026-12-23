import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalCofinal
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Slices over equivalent vertices

An edge of a quasicategory which is an equivalence gives a map between the slices over its ends,
over the quasicategory, which is a weak equivalence on the fibres: a map of slices over the base
is determined up to homotopy over the base by its value at the identity.

## Main results

* `SSet.overVertex.exists_transport`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

variable {S : SSet.{u}}

/-- Two edges of a right fibration over one edge with one end are joined by an edge over a
vertex. -/
theorem IsRightFibration_o.exists_edge_over {K : SSet.{u}} {q : K ⟶ S} (hq : IsRightFibration_o q)
    {v v' w : K _⦋0⦌} (a : Edge v w) (b : Edge v' w) (h : q.app _ a.edge = q.app _ b.edge) :
    ∃ c : Edge v v', q.app _ c.edge = S.σ 0 (q.app _ v) := by
  have w₀ : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm a.edge =
      stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm b.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, a.tgt_eq,
      b.tgt_eq]
  let f := horn₂₂.isPushout.desc (yonedaEquiv.symm a.edge) (yonedaEquiv.symm b.edge) w₀
  let t : S _⦋2⦌ := S.σ 0 (q.app _ a.edge)
  have sq : CommSq f Λ[2, 2].ι q (yonedaEquiv.symm t) := by
    refine ⟨horn₂₂.isPushout.hom_ext ?_ ?_⟩
    · rw [horn₂₂.isPushout.inl_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        yonedaEquiv_symm_comp]
      exact congrArg yonedaEquiv.symm (δ_comp_σ_succ_apply (0 : Fin 2) (q.app _ a.edge)).symm
    · rw [horn₂₂.isPushout.inr_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        yonedaEquiv_symm_comp]
      exact congrArg yonedaEquiv.symm
        (h.symm.trans (δ_comp_σ_self_apply (0 : Fin 2) (q.app _ a.edge)).symm)
  have := hq 1 2 (by decide)
  obtain ⟨⟨L⟩⟩ := this.sq_hasLift sq
  let s := yonedaEquiv L.l
  have h₁ : K.δ 1 s = a.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 2 1 (by decide), L.fac_left,
      horn₂₂.isPushout.inl_desc, Equiv.apply_symm_apply]
  have h₀ : K.δ 0 s = b.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 2 0 (by decide), L.fac_left,
      horn₂₂.isPushout.inr_desc, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (K.δ 2 s) ?_ ?_, ?_⟩
  · rw [← a.src_eq, ← h₁]
    exact (δ_comp_δ_apply (le_refl (1 : Fin 2)) s :)
  · rw [← b.src_eq, ← h₀]
    exact (δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) s :)
  · show q.app _ (K.δ 2 s) = _
    rw [δ_naturality_apply, ← yonedaEquiv_comp, L.fac_right, Equiv.apply_symm_apply]
    refine (δ_comp_σ_of_gt_apply (show (0 : Fin 1).castSucc < (1 : Fin 2) by decide) _).trans ?_
    rw [← δ_naturality_apply, a.src_eq]

/-- Maps at the ends of a cylinder and on the cylinder over a part glue. -/
theorem exists_endsDesc {P K : SSet.{u}} (A : P.Subcomplex) (u₀ u₁ : P ⟶ K)
    (h : (A : SSet.{u}) ⊗ Δ[1] ⟶ K) (h₀ : ι₀ ≫ h = A.ι ≫ u₀) (h₁ : ι₁ ≫ h = A.ι ≫ u₁) :
    ∃ f : (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ K,
      (∀ m σ t (hz : (σ, t) ∈ _), (∀ k, stdSimplex.asOrderHom t k = 0) →
        f.app m ⟨(σ, t), hz⟩ = u₀.app m σ) ∧
      (∀ m σ t (hz : (σ, t) ∈ _), (∀ k, stdSimplex.asOrderHom t k = 1) →
        f.app m ⟨(σ, t), hz⟩ = u₁.app m σ) ∧
      ∀ m σ t (hz : (σ, t) ∈ _) (hσ : σ ∈ A.obj m),
        f.app m ⟨(σ, t), hz⟩ = h.app m (⟨σ, hσ⟩, t) := by
  classical
  let val : ∀ m, (P ⊗ Δ[1]).obj m → K.obj m := fun m z ↦
    if hσ : z.1 ∈ A.obj m then h.app m (⟨z.1, hσ⟩, z.2)
    else if ∀ k, stdSimplex.asOrderHom z.2 k = 0 then u₀.app m z.1 else u₁.app m z.1
  have hA : ∀ m σ t (hσ : σ ∈ A.obj m), val m (σ, t) = h.app m (⟨σ, hσ⟩, t) :=
    fun m σ t hσ ↦ dif_pos hσ
  have hconst : ∀ {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) (c : Fin 2),
      (∀ k, stdSimplex.asOrderHom t k = c) →
        t = stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋1⦌ c) :=
    fun t c ht ↦ stdSimplex.ext _ _ fun k ↦ ht k
  have hv₀ : ∀ m σ t, (∀ k, stdSimplex.asOrderHom t k = 0) → val m (σ, t) = u₀.app m σ :=
    fun m σ t ht ↦ by
      by_cases hσ : σ ∈ A.obj m
      · rw [hA m σ t hσ, hconst t 0 ht]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) ⟨σ, hσ⟩
      · exact (dif_neg hσ).trans (if_pos ht)
  have hv₁ : ∀ m σ t, (∀ k, stdSimplex.asOrderHom t k = 1) → val m (σ, t) = u₁.app m σ :=
    fun m σ t ht ↦ by
      by_cases hσ : σ ∈ A.obj m
      · rw [hA m σ t hσ, hconst t 1 ht]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) ⟨σ, hσ⟩
      · exact (dif_neg hσ).trans
          (if_neg fun e ↦ absurd ((e 0).symm.trans (ht 0)) (by decide))
  refine ⟨{ app := fun m ↦ ↾fun z ↦ val m z.1, naturality := fun m m' g ↦ ?_ },
    fun m σ t _ ↦ hv₀ m σ t, fun m σ t _ ↦ hv₁ m σ t, fun m σ t _ ↦ hA m σ t⟩
  refine ConcreteCategory.hom_ext _ _ fun ⟨⟨σ, t⟩, hz⟩ ↦ ?_
  show val m' (P.map g σ, (Δ[1] : SSet.{u}).map g t) = K.map g (val m (σ, t))
  rcases hz with ⟨-, hb⟩ | ⟨hσ, -⟩
  · rcases (mem_boundary_one_iff _).1 hb with ht | ht
    · rw [hv₀ m σ t ht, hv₀ m' (P.map g σ) _ fun k ↦ ht (g.unop.toOrderHom k)]
      exact NatTrans.naturality_apply u₀ g σ
    · rw [hv₁ m σ t ht, hv₁ m' (P.map g σ) _ fun k ↦ ht (g.unop.toOrderHom k)]
      exact NatTrans.naturality_apply u₁ g σ
  · rw [hA m σ t hσ, hA m' (P.map g σ) _ (A.map g hσ)]
    exact NatTrans.naturality_apply h g ((⟨σ, hσ⟩, t) : ((A : SSet.{u}) ⊗ Δ[1]).obj m)

namespace overVertex

variable {x y z : S _⦋0⦌}

/-- A map of slices over the base restricts to the fibres. -/
def fibreRestrict (ψ : overVertex y ⟶ overVertex x) (hψ : ψ ≫ forget x = forget y)
    (a : (Δ[0] : SSet.{u}) ⟶ S) :
    (vertexFibre (forget y) a : SSet.{u}) ⟶ (vertexFibre (forget x) a : SSet.{u}) :=
  Subcomplex.lift ((vertexFibre (forget y) a).ι ≫ ψ) (by
    rintro m - ⟨z, rfl⟩
    obtain ⟨p, hp⟩ := z.2
    exact ⟨p, hp.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hψ m) z.1).symm⟩)

variable [Quasicategory S]

/-- There is a map of slices over the base with a given value at the identity. -/
theorem exists_lift_idVertex (v : (overVertex x) _⦋0⦌) (hv : (forget x).app _ v = y) :
    ∃ ψ : overVertex y ⟶ overVertex x, ψ ≫ forget x = forget y ∧
      ψ.app _ (idVertex y) = v := by
  have sq : CommSq (yonedaEquiv.symm v) (idAt y) (forget x) (forget y) := ⟨by
    rw [idAt_forget, yonedaEquiv_symm_comp, hv]⟩
  have := rightAnodyne_idAt y _ (show rightFibrations_o (forget x) from
    isRightFibration_overVertex_forget x)
  obtain ⟨⟨L⟩⟩ := this.sq_hasLift sq
  refine ⟨L.l, L.fac_right, yonedaEquiv.symm.injective ?_⟩
  rw [← yonedaEquiv_symm_comp]
  exact L.fac_left

/-- A map of a slice over the base which sends the identity into its component of the fibre is
homotopic to the identity on the fibres. -/
theorem nonempty_homotopy_fibreRestrict (ψ : overVertex y ⟶ overVertex y)
    (hψ : ψ ≫ forget y = forget y) (E : Edge (ψ.app _ (idVertex y)) (idVertex y))
    (hE : (forget y).app _ E.edge = S.σ 0 y) (a : (Δ[0] : SSet.{u}) ⟶ S) :
    Nonempty (Homotopy (fibreRestrict ψ hψ a) (𝟙 _)) := by
  let A : (overVertex y).Subcomplex := Subcomplex.range (idAt y)
  have hid : ∀ {m} (σ : (A : SSet.{u}).obj m),
      σ.1 = (overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (idVertex y) := by
    rintro m ⟨σ, p, rfl⟩
    show (overVertex y).map (stdSimplex.objEquiv p).op (idVertex y) = _
    rw [SimplexCategory.isTerminalZero.hom_ext (stdSimplex.objEquiv p)
      (SimplexCategory.const m.unop ⦋0⦌ 0)]
  let h : (A : SSet.{u}) ⊗ Δ[1] ⟶ overVertex y := snd _ _ ≫ yonedaEquiv.symm E.edge
  have hends : ∀ {m} (σ : (A : SSet.{u}).obj m) (c : Fin 2),
      h.app m (σ, stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋1⦌ c)) =
        (overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
          ((overVertex y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op E.edge) := fun σ c ↦ by
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  have h₀ : ι₀ ≫ h = A.ι ≫ ψ := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine (hends σ 0).trans (Eq.trans ?_ (congrArg (ψ.app m) (hid σ)).symm)
    rw [NatTrans.naturality_apply]
    refine congrArg _ ((congrArg (fun g ↦ (overVertex y).map (Quiver.Hom.op g) E.edge)
      (show _ = SimplexCategory.δ (1 : Fin 2) by ext i; fin_cases i; rfl)).trans E.src_eq)
  have h₁ : ι₁ ≫ h = A.ι ≫ 𝟙 _ := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine (hends σ 1).trans (Eq.trans ?_ (hid σ).symm)
    refine congrArg _ ((congrArg (fun g ↦ (overVertex y).map (Quiver.Hom.op g) E.edge)
      (show _ = SimplexCategory.δ (0 : Fin 2) by ext i; fin_cases i; rfl)).trans E.tgt_eq)
  obtain ⟨f₀, hv₀, hv₁, hA⟩ := exists_endsDesc A ψ (𝟙 _) h h₀ h₁
  let D := A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have sq : CommSq f₀ D.ι (forget y) (fst _ _ ≫ forget y) := by
    refine ⟨SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨σ, t⟩, hz⟩ ↦ ?_⟩
    show (forget y).app m (f₀.app m ⟨(σ, t), hz⟩) = (forget y).app m σ
    rcases id hz with ⟨-, hb⟩ | ⟨hσ, -⟩
    · rcases (mem_boundary_one_iff _).1 hb with ht | ht
      · rw [hv₀ m σ t hz ht]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hψ m) σ
      · rw [hv₁ m σ t hz ht]
        rfl
    · rw [hA m σ t hz hσ]
      refine Eq.trans ?_ (congrArg ((forget y).app m) (hid ⟨σ, hσ⟩)).symm
      rw [NatTrans.naturality_apply, forget_idVertex]
      show (forget y).app m ((overVertex y).map (stdSimplex.objEquiv t).op E.edge) = _
      rw [NatTrans.naturality_apply, hE]
      show S.map _ (S.map (SimplexCategory.σ 0).op y) = _
      rw [← S.map_comp_apply, ← op_comp,
        SimplexCategory.isTerminalZero.hom_ext (_ ≫ SimplexCategory.σ 0)
          (SimplexCategory.const m.unop ⦋0⦌ 0)]
  have hD : rightAnodyne D.ι := by
    refine rightAnodyne_unionProd ?_ _
    have hi := rightAnodyne_idAt (Sb := S) y
    have : Mono (idAt y) := stdSimplex.isTerminalObj₀.mono_from _
    rw [← Subfunctor.toRange_ι (idAt y)] at hi
    exact (rightAnodyne.cancel_left_of_respectsIso _ _).1 hi
  have := hD _ (show rightFibrations_o (forget y) from isRightFibration_overVertex_forget y)
  obtain ⟨⟨L⟩⟩ := this.sq_hasLift sq
  let F := vertexFibre (forget y) a
  refine ⟨Homotopy.ofCylinder (Subcomplex.lift (F.ι ▷ _ ≫ L.l) ?_) ?_ ?_⟩
  · rintro m - ⟨⟨⟨σ, hσ⟩, t⟩, rfl⟩
    obtain ⟨p, hp⟩ := hσ
    exact ⟨p, hp.trans (ConcreteCategory.congr_hom (NatTrans.congr_app L.fac_right m)
      ((σ, t) : (overVertex y ⊗ Δ[1]).obj m)).symm⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
    have hz : (ι₀ : overVertex y ⟶ _ ⊗ Δ[1]).app m σ.1 ∈ D.obj m :=
      Or.inl ⟨trivial, (mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl)⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app L.fac_left m) ⟨_, hz⟩).trans ?_
    exact hv₀ m _ _ hz fun _ ↦ rfl
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
    have hz : (ι₁ : overVertex y ⟶ _ ⊗ Δ[1]).app m σ.1 ∈ D.obj m :=
      Or.inl ⟨trivial, (mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl)⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app L.fac_left m) ⟨_, hz⟩).trans ?_
    exact hv₁ m _ _ hz fun _ ↦ rfl

/-- An edge as a vertex of the slice over its target. -/
def ofEdge (e : Edge y x) : (overVertex x) _⦋0⦌ :=
  ⟨e.edge, (congrArg (fun g ↦ S.map (Quiver.Hom.op g) e.edge)
    (show _ = SimplexCategory.δ (0 : Fin 2) by ext i; fin_cases i; rfl)).trans e.tgt_eq⟩

omit [Quasicategory S] in
theorem forget_ofEdge (e : Edge y x) : (forget x).app _ (ofEdge e) = y :=
  (forget_app_eq_δ _).trans e.src_eq

/-- The two maps of slices of an edge and a left inverse of it compose, on the fibres, to maps
homotopic to the identity. -/
theorem nonempty_homotopy_of_compStruct (e : Edge y x) (e' : Edge x y)
    (h : Edge.CompStruct e e' (Edge.id y)) {ψ : overVertex y ⟶ overVertex x}
    (hψ : ψ ≫ forget x = forget y) (hψe : ψ.app _ (idVertex y) = ofEdge e)
    {ψ' : overVertex x ⟶ overVertex y} (hψ' : ψ' ≫ forget y = forget x)
    (hψe' : ψ'.app _ (idVertex x) = ofEdge e') (a : (Δ[0] : SSet.{u}) ⟶ S) :
    Nonempty (Homotopy (fibreRestrict ψ hψ a ≫ fibreRestrict ψ' hψ' a) (𝟙 _)) := by
  have hlast : ∀ s : S _⦋2⦌, S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)).op s =
      S.δ 0 (S.δ 0 s) := fun s ↦ by
    refine Eq.trans ?_ (S.map_comp_apply _ _ s)
    refine congrArg (fun g ↦ S.map g s) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    fin_cases i
    rfl
  -- the edge to the identity of the target, over the edge
  let Ex : Edge (ofEdge e) (idVertex x) := Edge.mk
    (⟨S.σ 1 e.edge, by
      refine (hlast _).trans ?_
      refine (congrArg (S.δ 0) ((δ_comp_σ_of_le_apply
        (show (0 : Fin 2) ≤ (0 : Fin 1).castSucc by decide) e.edge :) :
          S.δ 0 (S.σ 1 e.edge) = S.σ 0 (S.δ 0 e.edge))).trans ?_
      rw [e.tgt_eq]
      exact δ_comp_σ_self_apply (0 : Fin 1) x⟩ : (overVertex x) _⦋1⦌)
    (Subtype.ext ((δ_val _ _).trans (δ_comp_σ_self_apply (1 : Fin 2) e.edge)))
    (Subtype.ext ((δ_val _ _).trans
      ((δ_comp_σ_of_le_apply (show (0 : Fin 2) ≤ (0 : Fin 1).castSucc by decide) e.edge).trans
        (congrArg (S.σ 0) e.tgt_eq))))
  -- the edge of the triangle
  let T : Edge (idVertex y) (ofEdge e') := Edge.mk
    (⟨h.simplex, (hlast _).trans (by rw [h.d₀, e'.tgt_eq])⟩ : (overVertex y) _⦋1⦌)
    (Subtype.ext ((δ_val _ _).trans h.d₁))
    (Subtype.ext ((δ_val _ _).trans h.d₀))
  obtain ⟨c, hc⟩ := (isRightFibration_overVertex_forget y).exists_edge_over
    ((Ex.map ψ').ofEq rfl hψe') T (by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hψ' _) Ex.edge).trans ?_
      refine (forget_app_eq_δ _).trans (Eq.trans ?_ ((forget_app_eq_δ T.edge).trans h.d₂).symm)
      exact δ_comp_σ_succ_apply (1 : Fin 2) e.edge)
  have hv : ψ'.app _ (ofEdge e) = (ψ ≫ ψ').app _ (idVertex y) := by rw [← hψe]; rfl
  refine nonempty_homotopy_fibreRestrict (ψ ≫ ψ') (by rw [Category.assoc, hψ', hψ])
    (c.ofEq hv rfl) ?_ a
  refine hc.trans (congrArg (S.σ 0) ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hψ' _) (ofEdge e)).trans (forget_ofEdge e)

/-- An equivalence edge gives a map of slices over the base, with the edge as value at the
identity, which is a weak equivalence on every fibre. -/
theorem exists_transport (e : Edge y x) (he : IsEquivalenceEdge_o e) :
    ∃ (ψ : overVertex y ⟶ overVertex x) (hψ : ψ ≫ forget x = forget y),
      ψ.app _ (idVertex y) = ofEdge e ∧
        ∀ a, Canon.IsWeakEquivalence (fibreRestrict ψ hψ a) := by
  obtain ⟨I⟩ := he
  obtain ⟨ψ, hψ, hψe⟩ := exists_lift_idVertex (ofEdge e) (forget_ofEdge e)
  obtain ⟨ψ', hψ', hψe'⟩ := exists_lift_idVertex (ofEdge I.inv) (forget_ofEdge I.inv)
  refine ⟨ψ, hψ, hψe, fun a ↦ ?_⟩
  obtain ⟨H⟩ := nonempty_homotopy_of_compStruct e I.inv I.homInvId hψ hψe hψ' hψe' a
  obtain ⟨H'⟩ := nonempty_homotopy_of_compStruct I.inv e I.invHomId hψ' hψe' hψ hψe a
  exact Canon.IsWeakEquivalence.of_homotopy_inverse _ _ H H'

end overVertex

end SSet
