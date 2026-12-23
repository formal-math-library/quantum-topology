/-
Families of maps with a property that extend uniquely from a part.
-/
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.PrLLimits.SliceFibration
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictionExtension

/-!
# Families that extend from a part

Maps `X ⟶ E` with a property extend from `U` when every family of maps on `U` extends to one
on `X`, given extensions over part of the parameters being kept.  Two extensions are then joined by
a homotopy with invertible components, so over a coCartesian fibration extension passes from the
total space and the base to the relative sections (compare Lurie, *Higher topos theory*,
4.3.2.15).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.ExtendsFamilies`, with `ExtendsFamilies.exists_homotopy`.
* `FieldTheoryResults.DefectTriple.hasExtensions_of_extends`: extension of relative sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X U E S : SSet.{u}}

/-- Families of maps with `K₁` on the part extend to families with `K`, given extensions being
kept. -/
def ExtendsFamilies (j : U ⟶ X) (K : (X ⟶ E) → Prop) (K₁ : (U ⟶ E) → Prop) : Prop :=
  ∀ ⦃T₀ T : SSet.{u}⦄ (i : T₀ ⟶ T) [Mono i] (f₀ : X ⊗ T₀ ⟶ E) (f₁ : U ⊗ T ⟶ E),
    j ▷ T₀ ≫ f₀ = U ◁ i ≫ f₁ → (∀ t, K (lift (𝟙 X) (SSet.const t) ≫ f₀)) →
      (∀ t, K₁ (lift (𝟙 U) (SSet.const t) ≫ f₁)) →
        ∃ g : X ⊗ T ⟶ E, j ▷ T ≫ g = f₁ ∧ X ◁ i ≫ g = f₀ ∧
          ∀ t, K (lift (𝟙 X) (SSet.const t) ≫ g)

variable {j : U ⟶ X} {K : (X ⟶ E) → Prop} {K₁ : (U ⟶ E) → Prop}

/-- **Two extensions are homotopic** by a homotopy with invertible components that is constant
where they are given to agree. -/
theorem ExtendsFamilies.exists_homotopy (h : ExtendsFamilies j K K₁) (hK₁ : ∀ f, K f → K₁ (j ≫ f))
    {T₀ T : SSet.{u}} (i : T₀ ⟶ T) (g g' : X ⊗ T ⟶ E)
    (hj : j ▷ T ≫ g = j ▷ T ≫ g') (hi : X ◁ i ≫ g = X ◁ i ≫ g')
    (hg : ∀ t, K (lift (𝟙 X) (SSet.const t) ≫ g))
    (hg' : ∀ t, K (lift (𝟙 X) (SSet.const t) ≫ g')) :
    ∃ H : (X ⊗ T) ⊗ Δ[1] ⟶ E, ι₀ ≫ H = g ∧ ι₁ ≫ H = g' ∧
      (∀ b, E.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ H))) ∧
      (j ▷ T) ▷ Δ[1] ≫ H = fst _ _ ≫ j ▷ T ≫ g ∧
      (X ◁ i) ▷ Δ[1] ≫ H = fst _ _ ≫ X ◁ i ≫ g := by
  classical
  let J : SSet.{u} := coherentIso.{u}
  let c₀ : T ⟶ T ⊗ J := lift (𝟙 T) (SSet.const coherentIso.x₀)
  let c₁ : T ⟶ T ⊗ J := lift (𝟙 T) (SSet.const coherentIso.x₁)
  let M : (T ⊗ J).Subcomplex :=
    Subcomplex.range c₀ ⊔ Subcomplex.range c₁ ⊔ Subcomplex.range (i ▷ J)
  let atSource : ∀ d, J.obj d → Prop := fun d w =>
    ∀ l, (w : ComposableArrows WalkingIso.{u} d.unop.len).obj l = WalkingIso.zero
  let val : ∀ d, (X ⊗ (M : SSet.{u})).obj d → E.obj d := fun d z =>
    if atSource d z.2.1.2 then g.app d (z.1, z.2.1.1) else g'.app d (z.1, z.2.1.1)
  have hx₀ : ∀ d (t : T.obj d), atSource d (c₀.app d t).2 := fun d t l => rfl
  have hx₁ : ∀ d (t : T.obj d), ¬ atSource d (c₁.app d t).2 := fun d t h =>
    absurd (congrArg WalkingIso.equivBool (h 0)) Bool.noConfusion
  have hagree : ∀ d (x : X.obj d) (t₀ : T₀.obj d),
      g.app d (x, i.app d t₀) = g'.app d (x, i.app d t₀) := fun d x t₀ =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hi d) ((x, t₀) : (X ⊗ T₀).obj d)
  have hv₀ : ∀ d (x : X.obj d) (t : T.obj d) (hm), val d (x, ⟨c₀.app d t, hm⟩) =
      g.app d (x, t) := fun d x t hm => if_pos (hx₀ d t)
  have hv₁ : ∀ d (x : X.obj d) (t : T.obj d) (hm), val d (x, ⟨c₁.app d t, hm⟩) =
      g'.app d (x, t) := fun d x t hm => if_neg (hx₁ d t)
  have hv₂ : ∀ d (x : X.obj d) (s : (T₀ ⊗ J).obj d) (hm), val d (x, ⟨(i ▷ J).app d s, hm⟩) =
      g.app d (x, i.app d s.1) := fun d x s hm => by
    by_cases hs : atSource d ((i ▷ J).app d s).2
    · exact if_pos hs
    · exact (if_neg hs).trans (hagree d x s.1).symm
  let f₀ : X ⊗ (M : SSet.{u}) ⟶ E :=
    { app := fun d => ↾(val d)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun ⟨x, ⟨z, hz⟩⟩ => by
        change val d' (X.map θ x, ⟨(T ⊗ J).map θ z, _⟩) = E.map θ (val d (x, ⟨z, hz⟩))
        rcases hz with (⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨s, rfl⟩
        · refine (congrArg (fun a => val d' (X.map θ x, a)) (Subtype.ext
            (NatTrans.naturality_apply c₀ θ t).symm : (_ : (M : SSet.{u}).obj d') =
              ⟨c₀.app d' (T.map θ t), Or.inl (Or.inl ⟨_, rfl⟩)⟩)).trans ?_
          refine ((hv₀ d' _ _ _).trans ?_).trans (congrArg (E.map θ) (hv₀ d x t _)).symm
          exact NatTrans.naturality_apply g θ ((x, t) : (X ⊗ T).obj d)
        · refine (congrArg (fun a => val d' (X.map θ x, a)) (Subtype.ext
            (NatTrans.naturality_apply c₁ θ t).symm : (_ : (M : SSet.{u}).obj d') =
              ⟨c₁.app d' (T.map θ t), Or.inl (Or.inr ⟨_, rfl⟩)⟩)).trans ?_
          refine ((hv₁ d' _ _ _).trans ?_).trans (congrArg (E.map θ) (hv₁ d x t _)).symm
          exact NatTrans.naturality_apply g' θ ((x, t) : (X ⊗ T).obj d)
        · refine (congrArg (fun a => val d' (X.map θ x, a)) (Subtype.ext
            (NatTrans.naturality_apply (i ▷ J) θ s).symm : (_ : (M : SSet.{u}).obj d') =
              ⟨(i ▷ J).app d' ((T₀ ⊗ J).map θ s), Or.inr ⟨_, rfl⟩⟩)).trans ?_
          refine ((hv₂ d' _ _ _).trans ?_).trans (congrArg (E.map θ) (hv₂ d x s _)).symm
          refine Eq.trans ?_
            (NatTrans.naturality_apply g θ ((x, i.app d s.1) : (X ⊗ T).obj d))
          exact congrArg (g.app d') (Prod.ext rfl (NatTrans.naturality_apply i θ s.1)) }
  obtain ⟨G, hGj, hGM, -⟩ := h M.ι f₀ (U ◁ fst T J ≫ j ▷ T ≫ g) (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, ⟨z, hz⟩⟩ => ?_
      change val d (j.app d y, ⟨z, hz⟩) = g.app d (j.app d y, z.1)
      rcases hz with (⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨s, rfl⟩
      · exact hv₀ d _ t _
      · exact (hv₁ d _ t _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hj d)
          ((y, t) : (U ⊗ T).obj d)).symm
      · exact hv₂ d _ s _)
    (fun ⟨z, hz⟩ => by
      by_cases hs : atSource (op ⦋0⦌) z.2
      · refine (congrArg K ?_).mpr (hg z.1)
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
        exact if_pos fun l => hs 0
      · refine (congrArg K ?_).mpr (hg' z.1)
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
        exact if_neg fun h => hs fun l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans
          (h 0))
    (fun z => (congrArg K₁ (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => rfl)).mpr
      (hK₁ _ (hg z.1)))
  let e : (Δ[1] : SSet.{u}) ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let H : (X ⊗ T) ⊗ Δ[1] ⟶ E := (α_ X T (Δ[1] : SSet.{u})).hom ≫ X ◁ (T ◁ e) ≫ G
  have hM : ∀ d (x : X.obj d) (z : (T ⊗ J).obj d) (hz : z ∈ M.obj d),
      G.app d (x, z) = val d (x, ⟨z, hz⟩) := fun d x z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hGM d) ((x, ⟨z, hz⟩) : (X ⊗ M).obj d)
  refine ⟨H, ?_, ?_, fun b => ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
    change G.app d (x, c₀.app d t) = _
    exact (hM d x _ (Or.inl (Or.inl ⟨t, rfl⟩))).trans (hv₀ d x t _)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
    change G.app d (x, c₁.app d t) = _
    exact (hM d x _ (Or.inl (Or.inr ⟨t, rfl⟩))).trans (hv₁ d x t _)
  · let Gb : J ⟶ E := lift (SSet.const b.1) (lift (SSet.const b.2) (𝟙 J)) ≫ G
    have : SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ H) =
        Gb.app _ coherentIso.hom.edge := by
      refine (congrArg SSet.yonedaEquiv (?_ : lift (SSet.const b) (𝟙 Δ[1]) ≫ H = e ≫ Gb)).trans
        ((SSet.yonedaEquiv_comp e Gb).trans (congrArg _ (Equiv.apply_symm_apply _ _)))
      exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => rfl
    rw [this]
    exact ⟨(coherentIso.invStructHom.map Gb).ofEq rfl⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨y, t⟩, s⟩ => ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hGj d)
      ((y, (t, e.app d s)) : (U ⊗ (T ⊗ J)).obj d)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t₀⟩, s⟩ => ?_
    exact (hM d x _ (Or.inr ⟨(t₀, e.app d s), rfl⟩)).trans (hv₂ d x (t₀, e.app d s) _)

/-- The end of a homotopy with invertible components has a property of maps that is kept by
invertible homotopies, if its start has. -/
theorem map_end_of_invertible {K : (X ⟶ E) → Prop}
    (hK : ∀ H : X ⊗ Δ[1] ⟶ E, K (ι₀ ≫ H) →
      (∀ x, E.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) →
        K (ι₁ ≫ H))
    {T : SSet.{u}} (G : (X ⊗ T) ⊗ Δ[1] ⟶ E)
    (hG : ∀ b, E.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ G)))
    (t : T _⦋0⦌) (h₀ : K (lift (𝟙 X) (SSet.const t) ≫ ι₀ ≫ G)) :
    K (lift (𝟙 X) (SSet.const t) ≫ ι₁ ≫ G) := by
  have e := hK (lift (𝟙 X) (SSet.const t) ▷ Δ[1] ≫ G) ((congrArg K (ι₀_comp_assoc _ _)).mpr h₀)
    fun x => by
      have ex : lift (SSet.const x) (𝟙 Δ[1]) ≫ lift (𝟙 X) (SSet.const t) ▷ Δ[1] =
          lift (SSet.const ((x, t) : (X ⊗ T) _⦋0⦌)) (𝟙 Δ[1]) :=
        SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => rfl
      rw [← Category.assoc, ex]
      exact hG (x, t)
  rwa [ι₁_comp_assoc] at e

/-- **Relative sections extend** when maps to the total space and to the base do. -/
theorem hasExtensions_of_extends {A V : SSet.{u}} {q : V ⟶ S} [Quasicategory S]
    (hq : IsCoCartesianFibration q) {v : X ⟶ S} [Mono j] {P : (X ⟶ V) → Prop}
    {P₁ : (U ⟶ V) → Prop} {m₁ : A ⟶ U} {B : A ⟶ V} {K : (X ⟶ V) → Prop}
    {K₁ : (U ⟶ V) → Prop} {L : (X ⟶ S) → Prop} {L₁ : (U ⟶ S) → Prop}
    (hV : ExtendsFamilies j K K₁) (hS : ExtendsFamilies j L L₁) (hL₁ : ∀ f, L f → L₁ (j ≫ f))
    (hKP : ∀ f, f ≫ q = v → P f → K f)
    (hKP₁ : ∀ f, f ≫ q = j ≫ v → m₁ ≫ f = B → P₁ f → K₁ f)
    (hKq : ∀ f, K f → L (f ≫ q)) (hv : L v)
    (hK : ∀ H : X ⊗ Δ[1] ⟶ V, K (ι₀ ≫ H) →
      (∀ x, V.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) →
        K (ι₁ ≫ H))
    (hP : ∀ f, f ≫ q = v → m₁ ≫ j ≫ f = B → P₁ (j ≫ f) → K f → P f) :
    HasExtensions q v j P P₁ (m₁ ≫ j) m₁ (𝟙 A) B := fun T₀ T i _ f₀ f₁ h₀q h₁q hc _ hAB hP₀
      hP₁ => by
  rw [Category.id_comp] at hAB
  have := hq.1
  have hvert : ∀ {W W' : SSet.{u}} (w : W' ⟶ W) (t : T _⦋0⦌),
      lift (𝟙 W') (SSet.const t) ≫ w ▷ T = w ≫ lift (𝟙 W) (SSet.const t) := fun w t => by
    rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id, comp_const]
  obtain ⟨g, hgj, hgi, hgK⟩ := hV i f₀ f₁ hc
    (fun t => hKP _ (by rw [Category.assoc, h₀q, lift_fst_assoc, Category.id_comp]) (hP₀ t))
    (fun t => hKP₁ _ (by rw [Category.assoc, h₁q, lift_fst_assoc, Category.id_comp]) (by
      rw [← Category.assoc, ← hvert, Category.assoc, hAB, lift_fst_assoc, Category.id_comp])
      (hP₁ t))
  obtain ⟨H, hH₀, hH₁, hHinv, hHj, hHi⟩ := hS.exists_homotopy hL₁ i (g ≫ q) (fst X T ≫ v)
    (by rw [reassoc_of% hgj, h₁q, whiskerRight_fst_assoc])
    (by rw [reassoc_of% hgi, h₀q, whiskerLeft_fst_assoc])
    (fun t => (congrArg L (Category.assoc _ _ _)).mp (hKq _ (hgK t)))
    (fun t => by rw [lift_fst_assoc, Category.id_comp]; exact hv)
  let Af : (X ⊗ T).Subcomplex := Subcomplex.range (j ▷ T) ⊔ Subcomplex.range (X ◁ i)
  have hHA : Af.ι ▷ Δ[1] ≫ H = fst _ _ ≫ Af.ι ≫ g ≫ q := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨z, hz⟩, s⟩ => ?_
    rcases hz with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hHj d)
        ((c, s) : ((U ⊗ T) ⊗ Δ[1]).obj d) :)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hHi d)
        ((c, s) : ((X ⊗ T₀) ⊗ Δ[1]).obj d) :)
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨G, hG, hG₀, hGq, hGc⟩ := exists_coCartesian_homotopy_extension (p := q) Af
    (fst _ _ ≫ Af.ι ≫ g) g H (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    (by rw [hHA]; simp only [Category.assoc]) hH₀.symm
    (fun k => by
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_degenerate
        (p := q) ((Af.ι ≫ g).app _ k))
      rw [lift_fst_assoc, SSet.const_comp]
      exact SSet.yonedaEquiv_const_one _)
    (fun b _ => by
      obtain ⟨e, he₁, he₂, he₃⟩ := hq.2 (g.app _ b)
        (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ H)) (by
          refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) _).trans ?_
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ _) b :)
          exact congrArg (H.app _) (Prod.ext (congrArg (fun f => (X ⊗ T).map f b)
            (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _))) |>.trans
              ((X ⊗ T).map_id_apply _ b)) (SSet.stdSimplex.ext _ _ fun i => by
              rw [Subsingleton.elim (α := Fin 1) i 0]; rfl)))
      exact ⟨e, he₁, he₂, he₃⟩)
  have hinv : ∀ b, V.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ G)) := fun b => by
    refine IsCoCartesianEdge.isInvertibleEdge_of_base hq.1 (Edge.mk' _) (hGc b) ?_
    refine (congrArg S.IsInvertibleEdge ?_).mpr (hHinv b)
    exact (SSet.yonedaEquiv_comp _ q).symm.trans
      (congrArg SSet.yonedaEquiv (by rw [Category.assoc, hGq]))
  have hout : ∀ {W : SSet.{u}} (w : W ⟶ X ⊗ T) (hw : Subcomplex.range w ≤ Af),
      w ≫ ι₁ ≫ G = w ≫ g := fun w hw => by
    rw [← Subcomplex.lift_ι w hw, Category.assoc, Category.assoc, ← ι₁_comp_assoc, hG,
      ι₁_fst_assoc]
  refine ⟨ι₁ ≫ G, by rw [Category.assoc, hGq, hH₁],
    (hout _ le_sup_left).trans hgj, (hout _ le_sup_right).trans hgi,
    by rw [comp_whiskerRight_assoc, hout _ le_sup_left, hgj, hAB], fun t => ?_⟩
  have hj' : j ≫ lift (𝟙 X) (SSet.const t) ≫ ι₁ ≫ G = lift (𝟙 U) (SSet.const t) ≫ f₁ := by
    rw [← Category.assoc, ← hvert, Category.assoc, hout _ le_sup_left, hgj]
  refine hP _ (by rw [Category.assoc, Category.assoc, hGq, hH₁, lift_fst_assoc,
      Category.id_comp]) ?_ ((congrArg P₁ hj').mpr (hP₁ t))
    (map_end_of_invertible hK G hinv t (by rw [hG₀]; exact hgK t))
  rw [hj', ← Category.assoc, ← hvert, Category.assoc, hAB, lift_fst_assoc, Category.id_comp]

end FieldTheoryResults.DefectTriple

end
