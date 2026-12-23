import Canon.HigherFusion.Ribbon.Proofs.FixedIntervals
import Canon.HigherFusion.Ribbon.Proofs.OrientedLabels
import Canon.Lemmas.HigherFusion.Ribbon.CanonicalNormal
import Canon.Lemmas.HigherFusion.Ribbon.RestTube

/-!
# Levels of tangles at rest over their intervals

A family of tangles rests on a set of heights when its curves are vertical lines there, with a
canonical trivialisation that does not depend on the height.  At a constant separated grid with a
rest profile the families that rest on each interval of heights are all of the level up to
homotopy: the preimages under the tubes of the profile bring any family to rest, and straight paths
make its trivialisations canonical.

## Main definitions

* `HigherFusion.IsRestedOn σ H`: rest on the heights in `H`.
* `HigherFusion.restedIntervals K v`: the part of a level at rest over the intervals of `v`.

## Main results

* `HigherFusion.isWeakEquivalence_restedIntervals_ι`
* `HigherFusion.map_mem_restedIntervals`: selections of intervals keep rest.
* `HigherFusion.exists_edge_rested`: a vertex at rest is joined, by an edge with degenerate
  restrictions to the intervals, to one that rests as far as the profile does.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle Set MonoidalCategory
open TangleGeneral.Labels HigherFusion.Ribbon

noncomputable section

namespace HigherFusion

attribute [local instance] inhabitedExtSimplexZero

/-- An operation on simplices and simplices of the interval, natural in the operators, joins its
values at the two constant ones. -/
theorem mk_eq_of_clockOperation {X Y : SSet.{0}} {f₀ f₁ : X ⟶ Y}
    (H : ∀ L : SimplexCategoryᵒᵖ, (Δ[1] : SSet.{0}).obj L → X.obj L → Y.obj L)
    (hH : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (β : (Δ[1] : SSet.{0}).obj L) (x : X.obj L),
      Y.map φ (H L β x) = H L' ((Δ[1] : SSet.{0}).map φ β) (X.map φ x))
    (h₀ : ∀ L x, H L (SSet.stdSimplex.const 1 0 L) x = f₀.app L x)
    (h₁ : ∀ L x, H L (SSet.stdSimplex.const 1 1 L) x = f₁.app L x) :
    HigherCat.HomotopyClass.mk f₀ = HigherCat.HomotopyClass.mk f₁ :=
  HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h :=
          { app := fun L => TypeCat.ofHom fun p => H L p.2 p.1
            naturality := fun L L' φ => by
              ext p : 3
              exact (hH φ p.2 p.1).symm }
        h₀ := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => h₀ L x
        h₁ := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => h₁ L x
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy f₀ f₁)).some

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- A point at another height. -/
def setHeight (x : Total 0 3 l) (t : ℝ) : Total 0 3 l :=
  (x.1, Function.update x.2.1 2 t, x.2.2)

/-- The height of a point at a given height. -/
theorem setHeight_height (x : Total 0 3 l) (t : ℝ) : (setHeight x t).2.1 2 = t :=
  show Function.update x.2.1 2 t 2 = t from Function.update_self ..

/-- Changing the height twice. -/
theorem setHeight_setHeight (x : Total 0 3 l) (t t' : ℝ) :
    setHeight (setHeight x t) t' = setHeight x t' :=
  Prod.ext rfl (Prod.ext (Function.update_idem _ _ _) rfl)

/-- The point at its own height. -/
theorem setHeight_self (x : Total 0 3 l) : setHeight x (x.2.1 2) = x :=
  Prod.ext rfl (Prod.ext (Function.update_eq_self _ _) rfl)

/-- A family rests on a set of heights: at these heights the curves do not depend on the height,
and the trivialisation kills the vertical, is canonical and does not depend on it either. -/
def IsRestedOn (σ : OrientedTangSimplex k l) (H : Set ℝ) : Prop :=
  ∀ x ∈ σ.M, x.2.1 2 ∈ H →
    IsCanonicalRows (tangleRows σ x) ∧ σ.normal x (Pi.single 2 1) = 0 ∧
      ∀ t ∈ H, setHeight x t ∈ σ.M ∧ σ.normal (setHeight x t) = σ.normal x

/-- Rest is kept by restriction of the parameters. -/
theorem IsRestedOn.spatial {σ : OrientedTangSimplex k l} {H : Set ℝ} (h : IsRestedOn σ H) {m : ℕ}
    (f : Fin (m + 1) → Fin (l + 1)) : IsRestedOn (σ.spatial f) H := fun x hx hxH => by
  obtain ⟨hc, hv, ht⟩ := h (Total.map f x) hx hxH
  refine ⟨(tangleRows_spatial f σ hx).symm ▸ hc, ?_, fun t htH => ?_⟩
  · rw [OrientedTangSimplex.spatial_normal f σ hx]
    exact hv
  · obtain ⟨hm, hn⟩ := ht t htH
    refine ⟨hm, ?_⟩
    rw [OrientedTangSimplex.spatial_normal f σ (x := setHeight x t) hm,
      OrientedTangSimplex.spatial_normal f σ hx]
    exact hn

/-- Straightening keeps rest. -/
theorem IsRestedOn.straightened {σ : OrientedTangSimplex k l} {H : Set ℝ} (h : IsRestedOn σ H)
    (β : (Δ[1] : SSet.{0}) _⦋l⦌) : IsRestedOn (σ.straightened β) H := fun x hx hxH => by
  obtain ⟨hc, hv, ht⟩ := h x hx hxH
  have hn := σ.straightened_normal_of_canonical β hx hc
  refine ⟨?_, hn ▸ hv, fun t htH => ?_⟩
  · rwa [show tangleRows (σ.straightened β) x = tangleRows σ x from
      funext fun j => funext fun i => congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ =>
        L (Pi.single i 1) j) hn]
  · obtain ⟨hm, hm'⟩ := ht t htH
    have hc' : IsCanonicalRows (tangleRows σ (setHeight x t)) := by
      rwa [show tangleRows σ (setHeight x t) = tangleRows σ x from
        funext fun j => funext fun i => congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ =>
          L (Pi.single i 1) j) hm']
    exact ⟨hm, (σ.straightened_normal_of_canonical β hm hc').trans (hm'.trans hn.symm)⟩

section RestPath

variable {v : ∀ i, IntSimplex (k i) 0} (hv : ∀ i, IsSeparatedFamily (v i)) {g : ℝ → ℝ}
  (hg : IsRestLevel (v 2) g) (σ : OrientedTangSimplex k l) (hσ : σ.I = constGrid v l)

/-- The point under moving is a change of the height. -/
theorem restPoint_eq_setHeight (β : (Δ[1] : SSet.{0}) _⦋l⦌) (x : Total 0 3 l) :
    OrientedTangSimplex.restPoint g β x =
      setHeight x (moveUp g (clock β x.2.2) x.2.1 2) :=
  Prod.ext rfl (Prod.ext (moveUp_eq_update _ _ _) rfl)

include hg in
/-- A height in an interval moves inside it. -/
theorem moveUp_two_mem {j : Fin (k 2 + 1)} (β : (Δ[1] : SSet.{0}) _⦋l⦌) (x : Total 0 3 l)
    (hx : x.2.1 2 ∈ Ioo ((v 2).a j default) ((v 2).b j default)) :
    moveUp g (clock β x.2.2) x.2.1 2 ∈ Ioo ((v 2).a j default) ((v 2).b j default) := by
  rw [moveUp_two]
  exact convex_Ioo _ _ hx (hg.mapsTo_interval j (Ioo_subset_Icc_self hx))
    (sub_nonneg.2 (clock_le_one _ _)) (clock_nonneg _ _) (sub_add_cancel 1 _)

/-- The heights in an interval lie in the boxes. -/
theorem Ioo_interval_subset (j : Fin (k 2 + 1)) :
    Ioo ((v 2).a j default) ((v 2).b j default) ⊆
      Ioo ((v 2).a 0 default) ((v 2).b (Fin.last (k 2)) default) :=
  Ioo_subset_Ioo ((v 2).a_mono 0 j (Fin.zero_le _) _) ((v 2).b_mono j _ (Fin.le_last _) _)

/-- A change of the height inside the boxes keeps them. -/
theorem setHeight_mem_boxFamily {x : Total 0 3 l} (hx : x.2 ∈ boxFamily (constGrid v l)) {t : ℝ}
    (ht : t ∈ Ioo ((v 2).a 0 default) ((v 2).b (Fin.last (k 2)) default)) :
    (setHeight x t).2 ∈ boxFamily (constGrid v l) := by
  refine (mem_boxFamily_constGrid v).2 fun i => ?_
  by_cases hi : i = 2
  · subst hi
    rwa [Function.update_self]
  · rw [Function.update_of_ne hi]
    exact (mem_boxFamily_constGrid v).1 hx i

/-- Where a family rests, bringing it to rest changes nothing. -/
theorem IsRestedOn.mem_restPath_iff {j : Fin (k 2 + 1)}
    (h : IsRestedOn σ (Ioo ((v 2).a j default) ((v 2).b j default)))
    (β : (Δ[1] : SSet.{0}) _⦋l⦌) {x : Total 0 3 l}
    (hx : x.2.1 2 ∈ Ioo ((v 2).a j default) ((v 2).b j default)) :
    (x ∈ (OrientedTangSimplex.restPath hv hg σ hσ β).M ↔ x ∈ σ.M) ∧
      (x ∈ σ.M → (OrientedTangSimplex.restPath hv hg σ hσ β).normal x = σ.normal x) := by
  have hm := moveUp_two_mem hg β x hx
  have hiff : OrientedTangSimplex.restPoint g β x ∈ σ.M ↔ x ∈ σ.M := by
    rw [restPoint_eq_setHeight]
    refine ⟨fun hp => ?_, fun hp => ((h x hp hx).2.2 _ hm).1⟩
    have := ((h _ hp (by rwa [setHeight_height])).2.2 _ hx).1
    rwa [setHeight_setHeight, setHeight_self] at this
  have hmem : x ∈ σ.M → x ∈ (OrientedTangSimplex.restPath hv hg σ hσ β).M := fun hp =>
    (OrientedTangSimplex.mem_restPath hv hg σ hσ β).2 ⟨hσ ▸ σ.subset_box x hp, hiff.2 hp⟩
  refine ⟨⟨fun hp => hiff.1 ((OrientedTangSimplex.mem_restPath hv hg σ hσ β).1 hp).2, hmem⟩,
    fun hp => ?_⟩
  obtain ⟨-, hker, ht⟩ := h x hp hx
  rw [OrientedTangSimplex.restPath_normal hv hg σ hσ β (hmem hp), restPoint_eq_setHeight,
    (ht _ hm).2, comp_moveUpDeriv g _ _ hker]

/-- Bringing to rest keeps rest on the intervals. -/
theorem IsRestedOn.restPath {j : Fin (k 2 + 1)}
    (h : IsRestedOn σ (Ioo ((v 2).a j default) ((v 2).b j default)))
    (β : (Δ[1] : SSet.{0}) _⦋l⦌) :
    IsRestedOn (OrientedTangSimplex.restPath hv hg σ hσ β)
      (Ioo ((v 2).a j default) ((v 2).b j default)) := fun x hx hxH => by
  have hxσ := (h.mem_restPath_iff hv hg σ hσ β hxH).1.1 hx
  have hn := (h.mem_restPath_iff hv hg σ hσ β hxH).2 hxσ
  obtain ⟨hc, hker, ht⟩ := h x hxσ hxH
  refine ⟨?_, hn ▸ hker, fun t htH => ?_⟩
  · rwa [show tangleRows (OrientedTangSimplex.restPath hv hg σ hσ β) x = tangleRows σ x from
      funext fun a => funext fun i => congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ =>
        L (Pi.single i 1) a) hn]
  · have hi := h.mem_restPath_iff hv hg σ hσ β (x := setHeight x t) (by rwa [setHeight_height])
    exact ⟨hi.1.2 (ht t htH).1, (hi.2 (ht t htH).1).trans ((ht t htH).2.trans hn.symm)⟩

/-- Brought fully to rest, a family is vertical where the profile is constant. -/
theorem restPath_one_vertical {H : Set ℝ} (hH : IsOpen H)
    (hbox : H ⊆ Ioo ((v 2).a 0 default) ((v 2).b (Fin.last (k 2)) default))
    (hconst : ∀ t ∈ H, ∀ t' ∈ H, g t = g t') {x : Total 0 3 l}
    (hx : x ∈ (OrientedTangSimplex.restPath hv hg σ hσ
      (SSet.stdSimplex.const 1 1 (op ⦋l⦌))).M) (hxH : x.2.1 2 ∈ H) :
    setHeight x (g (x.2.1 2)) ∈ σ.M ∧
      (OrientedTangSimplex.restPath hv hg σ hσ
        (SSet.stdSimplex.const 1 1 (op ⦋l⦌))).normal x =
        (σ.normal (setHeight x (g (x.2.1 2)))).comp (moveUpDeriv g 1 (x.2.1 2)) ∧
      moveUpDeriv g 1 (x.2.1 2) (Pi.single 2 1) = 0 ∧
      ∀ t ∈ H, setHeight x t ∈ (OrientedTangSimplex.restPath hv hg σ hσ
          (SSet.stdSimplex.const 1 1 (op ⦋l⦌))).M ∧
        (OrientedTangSimplex.restPath hv hg σ hσ
          (SSet.stdSimplex.const 1 1 (op ⦋l⦌))).normal (setHeight x t) =
        (OrientedTangSimplex.restPath hv hg σ hσ
          (SSet.stdSimplex.const 1 1 (op ⦋l⦌))).normal x := by
  have hd : ∀ t ∈ H, deriv g t = 0 := fun t ht => by
    have he : g =ᶠ[nhds t] fun _ => g t :=
      Filter.eventually_of_mem (hH.mem_nhds ht) fun t' ht' => hconst t' ht' t ht
    rw [he.deriv_eq, deriv_const]
  have hp : ∀ y : Total 0 3 l, OrientedTangSimplex.restPoint g
      (SSet.stdSimplex.const 1 1 (op ⦋l⦌)) y = setHeight y (g (y.2.1 2)) := fun y => by
    rw [restPoint_eq_setHeight, moveUp_two, clock_const_one, sub_self, zero_mul, zero_add,
      one_mul]
  obtain ⟨hb, hm⟩ := (OrientedTangSimplex.mem_restPath hv hg σ hσ _).1 hx
  rw [hp] at hm
  have hn := OrientedTangSimplex.restPath_normal hv hg σ hσ _ hx
  rw [hp, clock_const_one] at hn
  refine ⟨hm, hn, ?_, fun t ht => ?_⟩
  · funext i
    by_cases hi : i = 2
    · subst hi
      rw [moveUpDeriv_two, hd _ hxH]
      simp
    · rw [moveUpDeriv_of_ne _ _ _ _ hi]
      simp [hi]
  · have hpt : OrientedTangSimplex.restPoint g (SSet.stdSimplex.const 1 1 (op ⦋l⦌))
        (setHeight x t) = setHeight x (g (x.2.1 2)) := by
      rw [hp, setHeight_setHeight, setHeight_height, hconst t ht _ hxH]
    have ht' : setHeight x t ∈ (OrientedTangSimplex.restPath hv hg σ hσ
        (SSet.stdSimplex.const 1 1 (op ⦋l⦌))).M :=
      (OrientedTangSimplex.mem_restPath hv hg σ hσ _).2
        ⟨setHeight_mem_boxFamily hb (hbox ht), hpt ▸ hm⟩
    refine ⟨ht', ?_⟩
    rw [OrientedTangSimplex.restPath_normal hv hg σ hσ _ ht', hpt, hn, clock_const_one,
      setHeight_height]
    refine congrArg (σ.normal _).comp (ContinuousLinearMap.ext fun w => funext fun i => ?_)
    by_cases hi : i = 2
    · subst hi
      rw [moveUpDeriv_two, moveUpDeriv_two, hd t ht, hd _ hxH]
    · rw [moveUpDeriv_of_ne _ _ _ _ hi, moveUpDeriv_of_ne _ _ _ _ hi]

/-- Brought fully to rest and straightened, a family rests wherever the profile does. -/
theorem isRestedOn_straightened_restPath {H : Set ℝ} (hH : IsOpen H)
    (hbox : H ⊆ Ioo ((v 2).a 0 default) ((v 2).b (Fin.last (k 2)) default))
    (hconst : ∀ t ∈ H, ∀ t' ∈ H, g t = g t') :
    IsRestedOn ((OrientedTangSimplex.restPath hv hg σ hσ
      (SSet.stdSimplex.const 1 1 (op ⦋l⦌))).straightened
        (SSet.stdSimplex.const 1 1 (op ⦋l⦌))) H := fun x hx hxH => by
  set τ := OrientedTangSimplex.restPath hv hg σ hσ (SSet.stdSimplex.const 1 1 (op ⦋l⦌))
  obtain ⟨-, hn, hker, ht⟩ := restPath_one_vertical hv hg σ hσ hH hbox hconst (x := x) hx hxH
  refine ⟨τ.isCanonicalRows_straightened hx, ?_, fun t htH => ⟨(ht t htH).1, ?_⟩⟩
  · rw [τ.straightened_normal _ hx, OrientedTangSimplex.straightNormal]
    change lowerChange _ _ (τ.normal x (Pi.single 2 1)) = 0
    rw [hn, ContinuousLinearMap.comp_apply, hker, map_zero, map_zero]
  · have hr : tangleRows τ (setHeight x t) = tangleRows τ x :=
      funext fun a => funext fun i => congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ =>
        L (Pi.single i 1) a) (ht t htH).2
    rw [τ.straightened_normal _ (ht t htH).1, τ.straightened_normal _ hx,
      OrientedTangSimplex.straightNormal, OrientedTangSimplex.straightNormal, hr, (ht t htH).2]
    rfl

/-- A family at rest on an interval, brought fully to rest, rests where the profile takes constant
values in that interval. -/
theorem IsRestedOn.restPath_one {j : Fin (k 2 + 1)}
    (h : IsRestedOn σ (Ioo ((v 2).a j default) ((v 2).b j default))) {H : Set ℝ} (hH : IsOpen H)
    (hbox : H ⊆ Ioo ((v 2).a 0 default) ((v 2).b (Fin.last (k 2)) default))
    (hconst : ∀ t ∈ H, ∀ t' ∈ H, g t = g t')
    (hmem : ∀ t ∈ H, g t ∈ Ioo ((v 2).a j default) ((v 2).b j default)) :
    IsRestedOn (OrientedTangSimplex.restPath hv hg σ hσ
      (SSet.stdSimplex.const 1 1 (op ⦋l⦌))) H := fun x hx hxH => by
  obtain ⟨hm, hn, hker, ht⟩ := restPath_one_vertical hv hg σ hσ hH hbox hconst hx hxH
  obtain ⟨hc, hv0, -⟩ := h _ hm (by rw [setHeight_height]; exact hmem _ hxH)
  rw [comp_moveUpDeriv g _ _ hv0] at hn
  refine ⟨?_, hn ▸ hv0, ht⟩
  rwa [show tangleRows (OrientedTangSimplex.restPath hv hg σ hσ
      (SSet.stdSimplex.const 1 1 (op ⦋l⦌))) x = tangleRows σ (setHeight x (g (x.2.1 2))) from
    funext fun a => funext fun i => congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ =>
      L (Pi.single i 1) a) hn]

/-- Over a selection of one interval at rest bringing to rest changes nothing. -/
theorem IsRestedOn.restPath_reindex {j : Fin (k 2 + 1)}
    (h : IsRestedOn σ (Ioo ((v 2).a j default) ((v 2).b j default)))
    (β : (Δ[1] : SSet.{0}) _⦋l⦌) {k' : Fin 3 → ℕ}
    (f : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (hf : ∀ a, f 2 a = j) :
    (OrientedTangSimplex.restPath hv hg σ hσ β).reindex f = σ.reindex f := by
  have hI : (OrientedTangSimplex.restPath hv hg σ hσ β).I = σ.I :=
    (OrientedTangSimplex.restPath_I hv hg σ hσ β).trans hσ.symm
  have hheight : ∀ x : Total 0 3 l, x.2 ∈ boxFamily (fun i => (σ.I i).reindex (f i)) →
      x.2.1 2 ∈ Ioo ((v 2).a j default) ((v 2).b j default) := fun x hx => by
    have h2 := hx 2
    simp only [hσ, IntSimplex.reindex, hf, constGrid_a, constGrid_b] at h2
    exact h2
  have hM : ((OrientedTangSimplex.restPath hv hg σ hσ β).reindex f).M = (σ.reindex f).M := by
    ext x
    change (x ∈ _ ∧ x.2 ∈ boxFamily _) ↔ (x ∈ σ.M ∧ x.2 ∈ boxFamily _)
    rw [hI]
    exact and_congr_left fun hx => (h.mem_restPath_iff hv hg σ hσ β (hheight x hx)).1
  refine OrientedTangSimplex.ext_normal (PBordSimplex.ext ?_ hM) fun x hx => ?_
  · exact funext fun i => congrArg (fun I => (I i).reindex (f i)) hI
  have hx' := (Set.ext_iff.1 hM x).1 hx
  rw [OrientedTangSimplex.reindex_normal f _ hx, OrientedTangSimplex.reindex_normal f σ hx']
  exact (h.mem_restPath_iff hv hg σ hσ β (hheight x hx'.2)).2 hx'.1

end RestPath

section Levels

variable (K : (Fin 3 → SimplexCategory)ᵒᵖ) (v : ∀ i, IntSimplex (K.unop i).len 0)

/-- The part of a level with the intervals of a constant grid. -/
def orientedFixedIntervals : (OrientedTang.obj K).Subcomplex where
  obj _ := {σ | σ.I = constGrid v _}
  map f := fun σ (hσ : σ.I = constGrid v _) =>
    ((congrArg (fun J : ∀ i, IntSimplex (K.unop i).len _ =>
      fun i => (J i).spatial f.unop.toOrderHom) hσ).trans (constGrid_spatial v _) :)

/-- The part of a level at rest over the intervals of a constant grid. -/
def restedIntervals : (OrientedTang.obj K).Subcomplex where
  obj _ := {σ | σ.I = constGrid v _ ∧
    ∀ j, IsRestedOn σ (Ioo ((v 2).a j default) ((v 2).b j default))}
  map f := fun _ hσ => ⟨(orientedFixedIntervals K v).map f hσ.1,
    fun j => (hσ.2 j).spatial f.unop.toOrderHom⟩

/-- The families at rest have the intervals of the grid. -/
theorem restedIntervals_le : restedIntervals K v ≤ orientedFixedIntervals K v :=
  fun _ _ h => h.1

/-- Selections of intervals keep rest. -/
theorem map_mem_restedIntervals {K' : (Fin 3 → SimplexCategory)ᵒᵖ} (φ : K ⟶ K')
    {L : SimplexCategoryᵒᵖ} {σ : (OrientedTang.obj K).obj L}
    (hσ : σ ∈ (restedIntervals K v).obj L) :
    (OrientedTang.map φ).app L σ ∈
      (restedIntervals K' fun i => (v i).reindex (φ.unop i).toOrderHom).obj L := by
  change OrientedTangSimplex.reindex (fun i => (φ.unop i).toOrderHom) σ ∈ _
  have hI : σ.I = constGrid v _ := hσ.1
  refine ⟨?_, fun j x hx hxH => ?_⟩
  · exact funext fun i => congrArg (fun J => (J i).reindex (φ.unop i).toOrderHom) hI
  obtain ⟨hc, hker, ht⟩ := hσ.2 ((φ.unop 2).toOrderHom j) x hx.1 hxH
  have hn := OrientedTangSimplex.reindex_normal (fun i => (φ.unop i).toOrderHom) σ hx
  refine ⟨(tangleRows_reindex (fun i => (φ.unop i).toOrderHom) σ hx).symm ▸ hc, hn ▸ hker,
    fun t htH => ?_⟩
  obtain ⟨hm, hm'⟩ := ht t htH
  have hb : (setHeight x t).2 ∈ boxFamily
      (constGrid (fun i => (v i).reindex (φ.unop i).toOrderHom) L.unop.len) := by
    refine setHeight_mem_boxFamily ?_ ?_
    · have h := hx.2
      rw [hI] at h
      exact h
    · exact Ioo_subset_Ioo (((v 2).reindex _).a_mono 0 j (Fin.zero_le _) _)
        (((v 2).reindex _).b_mono j _ (Fin.le_last _) _) htH
  have hmem : setHeight x t ∈ (OrientedTangSimplex.reindex
      (fun i => (φ.unop i).toOrderHom) σ).M := ⟨hm, by rw [hI]; exact hb⟩
  refine ⟨hmem, ?_⟩
  rw [OrientedTangSimplex.reindex_normal _ σ hmem, hm', hn]

variable {K v}

/-- The families with fixed intervals, labelled by frames. -/
def fixedToLabelled :
    (orientedFixedIntervals K v : SSet.{0}) ≅ fixedIntervals (normalPlane 2 1) K v where
  hom := SSet.Subcomplex.lift ((orientedFixedIntervals K v).ι ≫ orientedTangIso.hom.app K)
    (by rintro L _ ⟨σ, rfl⟩; exact σ.2)
  inv := SSet.Subcomplex.lift
    ((fixedIntervals (normalPlane 2 1) K v).ι ≫ orientedTangIso.inv.app K)
    (by rintro L _ ⟨σ, rfl⟩; exact σ.2)
  hom_inv_id := by
    ext L σ : 4
    exact Subtype.ext (OrientedTangSimplex.ofLabelled_toLabelled _)
  inv_hom_id := by
    ext L σ : 4
    exact Subtype.ext (OrientedTangSimplex.toLabelled_ofLabelled _)

/-- The inclusion of the families with fixed separated intervals is a weak equivalence. -/
theorem isWeakEquivalence_orientedFixedIntervals_ι (hv : ∀ i, IsSeparatedFamily (v i)) :
    HigherCat.IsWeakEquivalence (orientedFixedIntervals K v).ι := by
  have h : (orientedFixedIntervals K v).ι = fixedToLabelled.hom ≫
      (fixedIntervals (normalPlane 2 1) K v).ι ≫ orientedTangIso.inv.app K := by
    ext L σ : 4
    exact (OrientedTangSimplex.ofLabelled_toLabelled _).symm
  rw [h]
  exact (HigherCat.isWeakEquivalence_of_isIso fixedToLabelled.hom).comp
    ((isWeakEquivalence_fixedIntervals_ι (k := 2) (n := 1) hv).comp
      (HigherCat.isWeakEquivalence_of_isIso _))

variable (hv : ∀ i, IsSeparatedFamily (v i)) {g : ℝ → ℝ} (hg : IsRestLevel (v 2) g)

/-- The simplices at rest with straightened trivialisations. -/
def restRetract :
    (orientedFixedIntervals K v : SSet.{0}) ⟶ (restedIntervals K v : SSet.{0}) where
  app L := TypeCat.ofHom fun σ =>
    ⟨(OrientedTangSimplex.restPath hv hg σ.1 σ.2
      (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌))).straightened
        (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌)),
      OrientedTangSimplex.restPath_I hv hg σ.1 σ.2 _, fun j =>
        isRestedOn_straightened_restPath hv hg σ.1 σ.2 isOpen_Ioo
          (Ioo_interval_subset (v := v) j)
          (hg.eq_of_mem j)⟩
  naturality L L' φ := by
    ext σ : 3
    refine Subtype.ext
      ((OrientedTangSimplex.straightened_spatial φ.unop.toOrderHom _ _).trans ?_).symm
    rw [OrientedTangSimplex.restPath_spatial hv hg σ.1 σ.2 _ φ.unop.toOrderHom
      ((orientedFixedIntervals K v).map φ σ.2)]
    rfl

/-- A map that brings a part of the fixed families to rest and straightens it is homotopic to
the identity when the part is kept by both operations. -/
theorem mk_eq_id_of_rest (S : (OrientedTang.obj K).Subcomplex)
    (hS : S ≤ orientedFixedIntervals K v)
    (hrest : ∀ L (σ : OrientedTangSimplex (fun i => (K.unop i).len) L.unop.len)
      (h : σ ∈ S.obj L) β, OrientedTangSimplex.restPath hv hg σ (hS L h) β ∈ S.obj L)
    (hstraight : ∀ L (σ : OrientedTangSimplex (fun i => (K.unop i).len) L.unop.len),
      σ ∈ S.obj L → ∀ β, σ.straightened β ∈ S.obj L)
    (R : (S : SSet.{0}) ⟶ (S : SSet.{0}))
    (hR : ∀ L (σ : S.obj L), (R.app L σ).1 = (OrientedTangSimplex.restPath hv hg σ.1 (hS L σ.2)
      (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌))).straightened
        (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌))) :
    HigherCat.HomotopyClass.mk R = HigherCat.HomotopyClass.mk (𝟙 (S : SSet.{0})) := by
  let P : (S : SSet.{0}) ⟶ (S : SSet.{0}) :=
    { app := fun L => TypeCat.ofHom fun σ =>
        ⟨OrientedTangSimplex.restPath hv hg σ.1 (hS L σ.2)
          (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌)), hrest L σ.1 σ.2 _⟩
      naturality := fun L L' φ => by
        ext σ : 3
        refine Subtype.ext ?_
        have hc : (Δ[1] : SSet.{0}).map (SimplexCategory.mkHom φ.unop.toOrderHom).op
            (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌)) =
            SSet.stdSimplex.const 1 1 (op ⦋L'.unop.len⦌) := rfl
        have h := OrientedTangSimplex.restPath_spatial hv hg σ.1 (hS L σ.2)
          (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌)) φ.unop.toOrderHom
          (hS L' (S.map φ σ.2))
        rw [hc] at h
        exact h.symm }
  refine Eq.trans (b := HigherCat.HomotopyClass.mk P) ?_ ?_
  · refine (mk_eq_of_clockOperation (X := (S : SSet.{0})) (Y := (S : SSet.{0}))
      (fun L β (σ : S.obj L) => (⟨(OrientedTangSimplex.restPath hv hg σ.1
      (hS L σ.2) (SSet.stdSimplex.const 1 1 (op ⦋L.unop.len⦌))).straightened β,
        hstraight L _ (hrest L σ.1 σ.2 _) β⟩ : S.obj L)) (fun {L L'} φ β σ => ?_)
      (fun L σ => Subtype.ext (OrientedTangSimplex.straightened_const_zero _))
      fun L σ => Subtype.ext (hR L σ).symm).symm
    refine Subtype.ext ((OrientedTangSimplex.straightened_spatial φ.unop.toOrderHom _ β).trans ?_)
    rw [OrientedTangSimplex.restPath_spatial hv hg σ.1 (hS L σ.2) _ φ.unop.toOrderHom
      (hS L' (S.map φ σ.2))]
    rfl
  · refine (mk_eq_of_clockOperation (X := (S : SSet.{0})) (Y := (S : SSet.{0}))
      (fun L β (σ : S.obj L) => (⟨OrientedTangSimplex.restPath hv hg σ.1
      (hS L σ.2) β, hrest L σ.1 σ.2 β⟩ : S.obj L)) (fun {L L'} φ β σ => ?_)
      (fun L σ => Subtype.ext (OrientedTangSimplex.restPath_const_zero hv hg σ.1 (hS L σ.2)))
      fun L σ => rfl).symm
    exact Subtype.ext (OrientedTangSimplex.restPath_spatial hv hg σ.1 (hS L σ.2) β
      φ.unop.toOrderHom (hS L' (S.map φ σ.2)))

include hv hg in
/-- **Levels at rest.** The inclusion of the families at rest over separated intervals with a rest
profile is a weak equivalence. -/
theorem isWeakEquivalence_restedIntervals_ι :
    HigherCat.IsWeakEquivalence (restedIntervals K v).ι := by
  rw [← SSet.Subcomplex.homOfLE_ι (restedIntervals_le K v)]
  refine HigherCat.IsWeakEquivalence.comp ?_ (isWeakEquivalence_orientedFixedIntervals_ι hv)
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (restRetract hv hg) ?_ ?_
  · exact mk_eq_id_of_rest hv hg (restedIntervals K v) (restedIntervals_le K v)
      (fun L σ h β => ⟨OrientedTangSimplex.restPath_I hv hg σ h.1 β,
        fun j => (h.2 j).restPath hv hg σ h.1 β⟩)
      (fun L σ h β => ⟨h.1, fun j => (h.2 j).straightened β⟩) _ fun L σ => rfl
  · exact mk_eq_id_of_rest hv hg (orientedFixedIntervals K v) le_rfl
      (fun L σ h β => OrientedTangSimplex.restPath_I hv hg σ h β)
      (fun L σ h β => h) _ fun L σ => rfl

include hv hg in
/-- **Joining to rest.** A vertex at rest is joined, by an edge at rest whose restrictions to
single intervals of heights are degenerate, to a vertex that rests on every open set of heights
on which the profile is constant with values in one interval. -/
theorem exists_edge_rested {σ : OrientedTangSimplex (fun i => (K.unop i).len) 0}
    (hσ : σ ∈ (restedIntervals K v).obj (op ⦋0⦌)) :
    ∃ e : OrientedTangSimplex (fun i => (K.unop i).len) 1,
      e ∈ (restedIntervals K v).obj (op ⦋1⦌) ∧ e.spatial (fun _ : Fin 1 => 0) = σ ∧
      (∀ (H : Set ℝ) (j : Fin ((K.unop 2).len + 1)), IsOpen H →
        H ⊆ Ioo ((v 2).a 0 default) ((v 2).b (Fin.last _) default) →
        (∀ t ∈ H, ∀ t' ∈ H, g t = g t') →
        (∀ t ∈ H, g t ∈ Ioo ((v 2).a j default) ((v 2).b j default)) →
          IsRestedOn (e.spatial fun _ : Fin 1 => 1) H) ∧
      ∀ (k' : Fin 3 → ℕ) (f : ∀ i : Fin 3, Fin (k' i + 1) →o Fin ((K.unop i).len + 1)),
        (∀ a b, f 2 a = f 2 b) →
          e.reindex f = (OrientedTangSimplex.reindex f σ).spatial fun _ : Fin 2 => 0 := by
  let α : Fin 2 →o Fin 1 := OrderHom.const _ 0
  have hI : (OrientedTangSimplex.spatial α σ).I = constGrid v 1 :=
    (orientedFixedIntervals K v).map (SimplexCategory.mkHom α).op hσ.1
  let id₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let e := OrientedTangSimplex.restPath hv hg (OrientedTangSimplex.spatial α σ) hI id₁
  have hend : ∀ b : Fin 2, e.spatial (fun _ : Fin 1 => b) =
      OrientedTangSimplex.restPath hv hg σ hσ.1 (SSet.stdSimplex.const 1 b (op ⦋0⦌)) := fun b => by
    have hα : (OrientedTangSimplex.spatial α σ).spatial (OrderHom.const (Fin 1) b) = σ := by
      rw [← OrientedTangSimplex.spatial_comp]
      exact (congrArg (fun f => OrientedTangSimplex.spatial f σ)
        (funext fun i => Subsingleton.elim (α := Fin 1) _ (id i))).trans
          (OrientedTangSimplex.spatial_id σ)
    have hβ : (Δ[1] : SSet.{0}).map (SimplexCategory.mkHom (OrderHom.const (Fin 1) b)).op id₁ =
        SSet.stdSimplex.const 1 b (op ⦋0⦌) := rfl
    refine (OrientedTangSimplex.restPath_spatial hv hg _ hI id₁ (OrderHom.const (Fin 1) b)
      (by rw [hα]; exact hσ.1)).trans ?_
    rw [hβ]
    congr 1
  refine ⟨e, ⟨OrientedTangSimplex.restPath_I hv hg _ hI _,
    fun j => ((hσ.2 j).spatial α).restPath hv hg _ hI _⟩,
    (hend 0).trans (OrientedTangSimplex.restPath_const_zero hv hg σ hσ.1), ?_, fun k' f hf => ?_⟩
  · intro H j hH hbox hconst hmem
    rw [hend 1]
    exact (hσ.2 j).restPath_one hv hg σ hσ.1 hH hbox hconst hmem
  · exact (((hσ.2 (f 2 0)).spatial α).restPath_reindex hv hg _ hI id₁ f fun a => hf a 0).trans
      (OrientedTangSimplex.spatial_reindex α f σ).symm

end Levels

end HigherFusion

end
