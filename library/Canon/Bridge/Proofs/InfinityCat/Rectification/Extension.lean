/-
Extending coCartesian sections on arrows from sections on the vertices.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.ArrowSpace
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Sections on the arrows

For a coCartesian fibration `p` over the nerve of `I` and `a : K ⟶ nerve I`, a slice section is
a map on the arrows out of `K`, over their targets, which sends the edges over degenerate edges
of `K` to coCartesian edges.  Restriction to the identities has the right lifting property
against inclusions: a slice section on the arrows out of a simplicial subset and an extension of
its restriction to `K` come from a slice section on the arrows out of `K`.

## Main results

* `InfinityCat.Rectification.exists_sliceSection`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C K : SSet.{u}} {p : C ⟶ nerve I} {a : K ⟶ nerve I}

/-- An edge of the arrows is vertical when it lies over a degenerate edge of `K`. -/
def IsVertical (a : K ⟶ nerve I) (e : (arrOver a : SSet.{u}) _⦋1⦌) : Prop :=
  ∃ v : K _⦋0⦌, (baseMap a).app _ e = K.σ 0 v

/-- A map on the arrows, over their targets, with coCartesian vertical edges. -/
def IsSliceSection (p : C ⟶ nerve I) (a : K ⟶ nerve I) (s : (arrOver a : SSet.{u}) ⟶ C) :
    Prop :=
  s ≫ p = tgtMap a ∧ ∀ e, IsVertical a e → IsCoCartesianEdge p (s.app _ e)

/-- Slice sections pull back along maps over the nerve. -/
theorem IsSliceSection.arrMap {K' : SSet.{u}} {f : K' ⟶ K} {a' : K' ⟶ nerve I} (w : f ≫ a = a')
    {s : (arrOver a : SSet.{u}) ⟶ C} (hs : IsSliceSection p a s) :
    IsSliceSection p a' (arrMap f w ≫ s) := by
  refine ⟨by rw [Category.assoc, hs.1, arrMap_tgtMap], fun e he => hs.2 _ ?_⟩
  obtain ⟨v, hv⟩ := he
  refine ⟨f.app _ v, ?_⟩
  show f.app _ ((baseMap a').app _ e) = _
  rw [hv, σ_naturality_apply]

/-- The edge `0 → 1` of the interval. -/
abbrev unitEdge : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- A component of a map on a cylinder is its value at a degenerate edge and the unit edge. -/
theorem component_eq {X Y : SSet.{u}} (G : X ⊗ Δ[1] ⟶ Y) (k : X _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G) = G.app _ (X.σ 0 k, unitEdge) := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (G.app _) (Prod.ext ?_ rfl)
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => X.map φ.op k)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The component of the contraction at an arrow starts at the identity. -/
theorem δ_one_contraction (e : (arrOver a : SSet.{u}) _⦋1⦌) :
    (arrOver a : SSet.{u}).δ 1 ((contraction a).app _ (e, unitEdge)) =
      (diag a).app _ ((baseMap a).app _ ((arrOver a : SSet.{u}).δ 1 e)) := by
  refine (δ_naturality_apply (contraction a) 1 (e, unitEdge)).symm.trans ?_
  have h : ((arrOver a : SSet.{u}) ⊗ Δ[1]).δ 1 (e, unitEdge) =
      ι₀.app _ ((arrOver a : SSet.{u}).δ 1 e) := Prod.ext rfl (by ext i : 1; fin_cases i; rfl)
  rw [h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_contraction a) _) _

/-- A slice section given on the identities and on the arrows out of a simplicial subset. -/
theorem exists_sliceSection (hp : IsCoCartesianFibration p) (L : K.Subcomplex)
    (s' : (arrOver (L.ι ≫ a) : SSet.{u}) ⟶ C) (hs' : IsSliceSection p (L.ι ≫ a) s')
    (t : K ⟶ C) (ht : t ≫ p = a) (hc : L.ι ≫ t = diag (L.ι ≫ a) ≫ s') :
    ∃ s : (arrOver a : SSet.{u}) ⟶ C, IsSliceSection p a s ∧
      arrMap L.ι rfl ≫ s = s' ∧ diag a ≫ s = t := by
  let R : SSet.{u} := (arrOver a : SSet.{u})
  let P : R.Subcomplex := L.preimage (baseMap a)
  let Q : R.Subcomplex := Subcomplex.range (diag a)
  let toPart : (P : SSet.{u}) ⟶ (arrOver (L.ι ≫ a) : SSet.{u}) :=
    { app := fun Δ => ↾fun z => ⟨(⟨z.1.1.1, z.2⟩, z.1.1.2), z.1.2⟩
      naturality := fun _ _ _ => rfl }
  obtain ⟨F, hFP, hFQ⟩ := exists_glue P Q (P ⊔ Q) le_rfl (toPart ≫ s')
    (Q.ι ≫ baseMap a ≫ t) (by
      intro Δ z hP hQ
      obtain ⟨x, rfl⟩ := hQ
      have hx : x ∈ L.obj Δ := hP
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hc Δ) ⟨x, hx⟩).symm)
  have hF : F ≫ p = (P ⊔ Q).ι ≫ tgtMap a := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    rcases z.2 with h | h
    · show p.app Δ (F.app Δ ⟨z.1, z.2⟩) = _
      rw [hFP Δ z.1 z.2 h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hs'.1 Δ) _
    · show p.app Δ (F.app Δ ⟨z.1, z.2⟩) = _
      rw [hFQ Δ z.1 z.2 h]
      obtain ⟨x, hx⟩ := h
      show p.app Δ (t.app Δ ((baseMap a).app Δ z.1)) = (tgtMap a).app Δ z.1
      rw [← hx]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app ht Δ) x
  -- the contraction keeps the two parts
  have hmem : Subcomplex.range ((P ⊔ Q).ι ▷ Δ[1] ≫ contraction a) ≤ P ⊔ Q := by
    rintro Δ _ ⟨⟨⟨z, hz⟩, u⟩, rfl⟩
    rcases hz with hz | ⟨x, rfl⟩
    · exact Or.inl hz
    · exact Or.inr ⟨x, (ConcreteCategory.congr_hom (NatTrans.congr_app (diag_contraction a) Δ)
        ((x, u) : (K ⊗ Δ[1]).obj Δ)).symm⟩
  let g : ((P ⊔ Q : R.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ C := Subcomplex.lift _ hmem ≫ F
  have hgι₀ : ι₀ ≫ g = (P ⊔ Q).ι ≫ baseMap a ≫ t := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_contraction a) Δ) z.1
    have hq : (contraction a).app Δ (ι₀.app Δ z.1) ∈ Q.obj Δ := ⟨_, h.symm⟩
    refine (hFQ Δ _ (Or.inr hq) hq).trans ?_
    show t.app Δ ((baseMap a).app Δ ((contraction a).app Δ (ι₀.app Δ z.1))) = _
    rfl
  obtain ⟨G, hGp, hGg, hG₀, hGe⟩ := hp.exists_coCartesian_homotopy_of_mono (P ⊔ Q).ι
    (baseMap a ≫ t) (contraction a ≫ tgtMap a) g
    (by rw [← Category.assoc, ι₀_contraction, Category.assoc, diag_tgtMap,
      Category.assoc _ t p, ht])
    (by rw [Category.assoc, hF, ← Category.assoc, Subcomplex.lift_ι, Category.assoc])
    hgι₀ (fun k => by
      rw [component_eq]
      rcases k.2 with hk | hk
      · show IsCoCartesianEdge p (F.app _ ⟨_, _⟩)
        rw [hFP _ _ _ (show _ ∈ P.obj _ from (L.map _ hk :))]
        exact hs'.2 _ ⟨⟨_, hk⟩, rfl⟩
      · obtain ⟨x, hx⟩ := hk
        have hq : (contraction a).app (op ⦋1⦌) (R.σ 0 k.1, unitEdge) ∈ Q.obj _ := by
          rw [← hx, ← σ_naturality_apply]
          exact ⟨K.σ 0 x, (ConcreteCategory.congr_hom
            (NatTrans.congr_app (diag_contraction a) _)
            ((K.σ 0 x, unitEdge) : (K ⊗ Δ[1]).obj (op ⦋1⦌))).symm⟩
        refine (congrArg (IsCoCartesianEdge p) (hFQ _ _ (Or.inr hq) hq)).mpr ?_
        show IsCoCartesianEdge p (t.app _ ((baseMap a).app _ (R.σ 0 k.1)))
        rw [σ_naturality_apply, σ_naturality_apply]
        exact isCoCartesianEdge_σ_zero hp.1 _)
  refine ⟨ι₁ ≫ G, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hGp, ← Category.assoc, ι₁_contraction, Category.id_comp]
  · -- an edge out of an identity over a degenerate edge goes to a coCartesian edge
    have key : ∀ (w : R _⦋1⦌) (v : K _⦋0⦌), (baseMap a).app _ w = K.σ 0 v →
        R.δ 1 w = (diag a).app _ v → IsCoCartesianEdge p ((ι₁ ≫ G).app _ w) := fun w v hw hw₁ => by
      have hc₀ : G.app _ (w, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 unitEdge)) =
          C.σ 0 (t.app _ v) := by
        have e : ((w, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 unitEdge)) :
            (R ⊗ Δ[1]).obj _) = ι₀.app _ w := Prod.ext rfl (by ext i : 1; fin_cases i <;> rfl)
        rw [e]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ _) w).trans ?_
        show t.app _ ((baseMap a).app _ w) = _
        rw [hw, σ_naturality_apply]
      have hcomp : ∀ k : R _⦋0⦌, IsCoCartesianEdge p (G.app _ (R.σ 0 k, unitEdge)) := fun k =>
        component_eq G k ▸ hGe k
      have hG : ∀ q q' : (R ⊗ Δ[1]).obj (op ⦋1⦌), q.1 = q'.1 → q.2 = q'.2 →
          IsCoCartesianEdge p (G.app _ q') → IsCoCartesianEdge p (G.app _ q) :=
        fun q q' h h' hq => (Prod.ext h h' : q = q') ▸ hq
      have hd : IsCoCartesianEdge p (G.app _ (w, unitEdge)) := by
        let T : (R ⊗ Δ[1]).obj (op ⦋2⦌) := (R.σ 1 w, (Δ[1] : SSet.{u}).σ 0 unitEdge)
        have h₁ : C.δ 1 (G.app _ T) = G.app _ (w, unitEdge) := by
          refine (δ_naturality_apply _ _ _).symm.trans ?_
          exact congrArg (G.app _) (Prod.ext (δ_comp_σ_self_apply (i := 1) w)
            (by ext i : 1; fin_cases i <;> rfl))
        rw [← h₁]
        refine IsCoCartesianEdge.of_degenerate_triangle hp.1 _ (t.app _ v) ?_ ?_
        · rw [← hc₀]
          refine (δ_naturality_apply _ _ _).symm.trans ?_
          exact congrArg (G.app _) (Prod.ext (δ_comp_σ_succ_apply (i := 1) w)
            (by ext i : 1; fin_cases i <;> rfl))
        · rw [← δ_naturality_apply]
          refine hG _ (R.σ 0 (R.δ 0 w), unitEdge) ?_ ?_ (hcomp (R.δ 0 w))
          · exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl w
          · ext i : 1; fin_cases i <;> rfl
      let T : (R ⊗ Δ[1]).obj (op ⦋2⦌) := (R.σ 0 w, (Δ[1] : SSet.{u}).σ 1 unitEdge)
      have h₁ : C.δ 0 (G.app _ T) = (ι₁ ≫ G).app _ w := by
        refine (δ_naturality_apply _ _ _).symm.trans ?_
        exact congrArg (G.app _) (Prod.ext (δ_comp_σ_self_apply (i := 0) w)
          (by ext i : 1; fin_cases i <;> rfl))
      rw [← h₁]
      refine IsCoCartesianEdge.of_triangle hp.1 _ ?_ ?_
      · rw [← δ_naturality_apply]
        refine hG _ (R.σ 0 ((diag a).app _ v), unitEdge) ?_ ?_ (hcomp ((diag a).app _ v))
        · exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
            w).trans (congrArg (R.σ 0) hw₁)
        · ext i : 1; fin_cases i <;> rfl
      · rw [← δ_naturality_apply]
        refine hG _ (w, unitEdge) ?_ ?_ hd
        · exact δ_comp_σ_succ_apply (i := 0) w
        · ext i : 1; fin_cases i <;> rfl
    rintro e ⟨v, hv⟩
    -- the triangle from the identity through the ends of `e`
    let T : R _⦋2⦌ := (contraction a).app _ (R.σ 0 e, (Δ[1] : SSet.{u}).σ 1 unitEdge)
    have hv₁ : (baseMap a).app _ (R.δ 1 e) = v := by
      rw [δ_naturality_apply, hv]
      exact δ_comp_σ_succ_apply (i := 0) v
    have h₀ : R.δ 0 T = e := by
      refine (δ_naturality_apply _ _ _).symm.trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_contraction a) _) e)
      exact congrArg ((contraction a).app _) (Prod.ext (δ_comp_σ_self_apply (i := 0) e)
        (by ext i : 1; fin_cases i <;> rfl))
    have h₂ : R.δ 2 T = (contraction a).app _ (R.σ 0 (R.δ 1 e), unitEdge) := by
      refine (δ_naturality_apply _ _ _).symm.trans ?_
      exact congrArg ((contraction a).app _) (Prod.ext
        (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e)
        (by ext i : 1; fin_cases i <;> rfl))
    have h₁ : R.δ 1 T = (contraction a).app _ (e, unitEdge) := by
      refine (δ_naturality_apply _ _ _).symm.trans ?_
      exact congrArg ((contraction a).app _) (Prod.ext (δ_comp_σ_succ_apply (i := 0) e)
        (by ext i : 1; fin_cases i <;> rfl))
    have hg := key ((contraction a).app _ (R.σ 0 (R.δ 1 e), unitEdge)) v ?_ ?_
    rotate_left
    · show (baseMap a).app _ (R.σ 0 (R.δ 1 e)) = _
      rw [σ_naturality_apply, hv₁]
    · exact (δ_one_contraction _).trans (congrArg ((diag a).app _)
        ((congrArg ((baseMap a).app _) (δ_comp_σ_succ_apply (i := 0) (R.δ 1 e))).trans hv₁))
    conv => arg 2; rw [← h₀]
    rw [δ_naturality_apply]
    refine IsCoCartesianEdge.of_triangle hp.1 _ ?_ ?_
    · rw [← δ_naturality_apply, h₂]
      exact hg
    · rw [← δ_naturality_apply, h₁]
      exact key _ v (show (baseMap a).app _ e = _ from hv)
        ((δ_one_contraction e).trans (congrArg ((diag a).app _) hv₁))
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    have hz : (arrMap L.ι rfl).app Δ z ∈ P.obj Δ := z.1.1.2
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun φ => ι₁ ≫ φ) hGg) Δ) ⟨_, Or.inl hz⟩
    refine h.trans ?_
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_contraction a) Δ)
      ((arrMap L.ι rfl).app Δ z)
    show F.app Δ ⟨(contraction a).app Δ _, _⟩ = _
    refine Eq.trans ?_ ((hFP Δ _ (Or.inl hz) hz).trans rfl)
    exact congrArg (F.app Δ) (Subtype.ext h')
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hx : (diag a).app Δ x ∈ Q.obj Δ := ⟨x, rfl⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun φ => ι₁ ≫ φ) hGg) Δ) ⟨_, Or.inr hx⟩
    refine h.trans ?_
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_contraction a) Δ)
      ((diag a).app Δ x)
    show F.app Δ ⟨(contraction a).app Δ _, _⟩ = _
    refine Eq.trans ?_ ((hFQ Δ _ (Or.inr hx) hx).trans rfl)
    exact congrArg (F.app Δ) (Subtype.ext h')

end

end InfinityCat.Rectification
