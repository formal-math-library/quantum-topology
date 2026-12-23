import Canon.CategoryTheory.Presentable.DGCategory.Cont
import Canon.InfinityCat.AccessibleFunctor
import Canon.InfinityCat.ConeLeg
import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.ENat.Lattice

/-!
# Tests for accessible functors

A map between nerves of preorders is accessible exactly when, for some regular cardinal `κ`, it
keeps the least upper bounds of the small sets in which every subset of fewer than `κ` elements
has an upper bound.  So every monotone map out of a small preorder is accessible, in particular
the map from `ℕ∞` to the two truth values that recognises `⊤`, which does not preserve all small
colimits; the successor of the ordinals of the small universe is not accessible, its failures
occurring at every regular cardinal.

Identities, composites and functors that preserve small colimits are accessible, and for maps of
quasicategories the notion is that of `SSet.IsAccessibleMap`.
-/

namespace InfinityCat.AccessibleFunctorSanity

universe w u

open CategoryTheory Simplicial Opposite SSet

variable {C D E : SSet.{u}}

/-- The notion agrees with the one of presentable DG categories. -/
theorem isAccessibleFunctor_iff_isAccessibleMap (F : C ⟶ D) :
    IsAccessibleFunctor.{w} F ↔ SSet.IsAccessibleMap.{w} F :=
  Iff.rfl

/-- A functor that preserves all small colimits is accessible. -/
theorem isAccessibleFunctor_of_preservesSmallColimits {F : C ⟶ D}
    (h : PreservesSmallColimits.{w} F) : IsAccessibleFunctor.{w} F :=
  ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, fun K hK p c _ hc => h K hK p c hc⟩

/-- The identity is accessible. -/
theorem isAccessibleFunctor_id (C : SSet.{u}) : IsAccessibleFunctor.{w} (𝟙 C) := by
  refine ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, fun K hK p c _ hc => ?_⟩
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩

/-- A composite of accessible functors is accessible, at the greater of the two cardinals. -/
theorem isAccessibleFunctor_comp {F : C ⟶ D} {G : D ⟶ E} (hF : IsAccessibleFunctor.{w} F)
    (hG : IsAccessibleFunctor.{w} G) : IsAccessibleFunctor.{w} (F ≫ G) := by
  obtain ⟨κ, hκ, hF⟩ := hF
  obtain ⟨τ, hτ, hG⟩ := hG
  have hle : ∀ {ρ : Cardinal.{w}} {K : SSet.{u}}, ρ ≤ max κ τ →
      IsCardinalFiltered.{w} (max κ τ) K → IsCardinalFiltered.{w} ρ K :=
    fun hρ h => ⟨h.1, fun A p hA => h.2 A p (hA.trans_le (Cardinal.lift_le.2 hρ))⟩
  refine ⟨max κ τ, ?_, fun K hK p c hK' hc => ?_⟩
  · rcases le_total κ τ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  · obtain ⟨c₁, a₁, l₁, h₁⟩ := hF K hK p c (hle (le_max_left κ τ) hK') hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ := hG K hK _ c₁ (hle (le_max_right κ τ) hK') h₁
    rw [MapsToColimit, ← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

/-- An accessible functor is continuous at every cardinal above some regular one. -/
theorem exists_forall_le_mapsToColimit {F : C ⟶ D} (hF : IsAccessibleFunctor.{w} F) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ τ : Cardinal.{w}, κ ≤ τ →
      ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
        (c : (coconeSpace p) _⦋0⦌),
        IsCardinalFiltered.{w} τ K → IsColimitCocone c → MapsToColimit F c := by
  obtain ⟨κ, hκ, hF⟩ := hF
  exact ⟨κ, hκ, fun τ hτ K hK p c hK' => hF K hK p c
    ⟨hK'.1, fun A q hA => hK'.2 A q (hA.trans_le (Cardinal.lift_le.2 hτ))⟩⟩

/-! ### Nerves of preorders -/

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- A map between nerves of preorders, on elements. -/
def onElements (F : nerve P ⟶ nerve Q) (x : P) : Q :=
  nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm x))

/-- The value on a vertex is the value on its element. -/
theorem onElements_nerveEquiv (F : nerve P ⟶ nerve Q) (x : (nerve P) _⦋0⦌) :
    onElements F (nerveEquiv x) = nerveEquiv (F.app (op ⦋0⦌) x) :=
  congrArg (fun z => nerveEquiv (F.app (op ⦋0⦌) z)) (nerveEquiv.symm_apply_apply x)

/-- The vertices of a diagram on a `κ`-filtered simplicial set have, within themselves, an
upper bound for each of their subsets of fewer than `κ` elements. -/
theorem exists_le_of_isCardinalFiltered {κ : Cardinal.{w}} {K : SSet.{u}}
    (hK : IsCardinalFiltered.{w} κ K) (p : K ⟶ nerve P) (T : Set P)
    (hT : T ⊆ Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) (hTκ : HasCardinalLT T κ) :
    ∃ b ∈ Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k), b ∈ upperBounds T := by
  choose k hk using fun t : T => hT t.2
  obtain ⟨f, hf⟩ := DiscreteDiagram.exists_surjective_N T
  have hg : Function.Surjective fun t : (DiscreteDiagram.sset T).N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ n : ℕ, (DiscreteDiagram.sset T).nonDegenerate n) :=
    fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
  obtain ⟨c⟩ := hK.2 (DiscreteDiagram.sset T) (DiscreteDiagram.hom k)
    (hTκ.of_surjective _ (hg.comp hf))
  refine ⟨nerveEquiv (p.app _ (coconeApex c)), ⟨coconeApex c, rfl⟩, fun t ht => ?_⟩
  have e := (coconeLeg c (⟨t, ht⟩ : T)).map p
  have h := DiscreteDiagram.le_of_nerve_edge e.edge
  rw [e.src_eq, e.tgt_eq, DiscreteDiagram.hom_app_zero] at h
  exact (hk ⟨t, ht⟩).symm.le.trans h

/-- Characterisation for nerves of preorders: a map is accessible exactly when, for some regular
cardinal `κ`, it keeps the least upper bound of every small set in which every subset of fewer
than `κ` elements has an upper bound. -/
theorem isAccessibleFunctor_nerve_iff (F : nerve P ⟶ nerve Q) :
    IsAccessibleFunctor.{w} F ↔ ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ (s : Set P) (a : P),
      Small.{w} s → (∀ T ⊆ s, HasCardinalLT T κ → ∃ b ∈ s, b ∈ upperBounds T) →
      IsLUB s a → IsLUB (onElements F '' s) (onElements F a) := by
  constructor
  · rintro ⟨κ, hκ, h⟩
    refine ⟨κ, hκ, fun s a hs hdir ha => ?_⟩
    let i : nerve s ⟶ nerve P := nerveMap (Subtype.mono_coe (· ∈ s)).functor
    have hr : (Set.range fun k : (nerve s) _⦋0⦌ => nerveEquiv (i.app _ k)) = s := by
      ext x
      refine ⟨?_, fun hx => ⟨nerveEquiv.symm ⟨x, hx⟩, rfl⟩⟩
      rintro ⟨k, rfl⟩
      exact (nerveEquiv k).2
    have hF : IsCardinalFiltered.{w} κ (nerve s) := by
      refine (SSet.isCardinalFiltered_nerve_iff_bddAbove κ).2 fun T hT => ?_
      obtain ⟨b, hb, hb'⟩ := hdir (Subtype.val '' T) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
        (hT.of_surjective (fun t : T => (⟨t.1.1, t.1, t.2, rfl⟩ : Subtype.val '' T))
          fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩)
      exact ⟨⟨b, hb⟩, fun x hx => hb' ⟨x, hx, rfl⟩⟩
    obtain ⟨c, hc⟩ := (exists_coconeApex_eq_nerve_iff i a).2 (by rw [hr]; exact ha.1)
    have := h (nerve s) (small_nerve_obj s) i c hF
      ((isColimitCocone_nerve_iff_isLUB i c).2 (by rw [hr, hc]; exact ha))
    rw [mapsToColimit_nerve_iff_isLUB] at this
    convert this using 1
    · conv_lhs => rw [← hr, ← Set.range_comp]
      refine congrArg Set.range (funext fun k => ?_)
      exact onElements_nerveEquiv F (i.app _ k)
    · rw [← hc]
      exact onElements_nerveEquiv F (coconeApex c)
  · rintro ⟨κ, hκ, h⟩
    refine ⟨κ, hκ, fun K hK p c hF hc => ?_⟩
    rw [mapsToColimit_nerve_iff_isLUB]
    have := hK (op ⦋0⦌)
    have := h (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) (nerveEquiv (coconeApex c))
      (small_range _) (fun T hT hTκ => exists_le_of_isCardinalFiltered hF p T hT hTκ)
      ((isColimitCocone_nerve_iff_isLUB p c).1 hc)
    convert this using 1
    · rw [← Set.range_comp]
      refine congrArg Set.range (funext fun k => ?_)
      exact (onElements_nerveEquiv F (p.app _ k)).symm
    · exact (onElements_nerveEquiv F (coconeApex c)).symm

/-- Example: every monotone map out of a small preorder is accessible, for a regular cardinal
above the number of its elements. -/
theorem isAccessibleFunctor_of_small [Small.{w} P] (F : nerve P ⟶ nerve Q) :
    IsAccessibleFunctor.{w} F := by
  have hmono : Monotone (onElements F) := fun x y hxy => by
    have e := (nerve.edgeMk (homOfLE hxy)).map F
    have h := DiscreteDiagram.le_of_nerve_edge e.edge
    rw [e.src_eq, e.tgt_eq] at h
    exact h
  obtain ⟨κ, hκ, hP⟩ : ∃ κ : Cardinal.{w}, κ.IsRegular ∧ HasCardinalLT P κ := by
    refine ⟨Order.succ (max Cardinal.aleph0 (Cardinal.mk (Shrink.{w} P))),
      Cardinal.isRegular_succ (le_max_left _ _), ?_⟩
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{w} P), hasCardinalLT_iff_cardinal_mk_lt]
    exact (le_max_right _ _).trans_lt (Order.lt_succ _)
  refine (isAccessibleFunctor_nerve_iff F).2 ⟨κ, hκ, fun s a _ hdir ha => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hdir s subset_rfl (hP.of_injective Subtype.val Subtype.val_injective)
  have hab : a ≤ b := ha.2 hb'
  exact ⟨fun _ ⟨x, hx, e⟩ => e ▸ hmono (ha.1 hx),
    fun y hy => (hmono hab).trans (hy ⟨b, hb, rfl⟩)⟩

/-- The map from `ℕ∞` to the truth values that recognises `⊤`. -/
noncomputable def isTop : nerve ℕ∞ ⟶ nerve Prop :=
  nerveMap (Monotone.functor (f := fun x : ℕ∞ => x = ⊤) fun _ _ hxy hx => top_unique (hx ▸ hxy))

/-- Example: the map that recognises `⊤` is accessible, though it carries the least upper bound
`⊤` of the natural numbers to truth, which is not that of falsity alone, so it does not preserve
small colimits. -/
theorem isAccessibleFunctor_isTop :
    IsAccessibleFunctor.{0} isTop ∧ ¬ PreservesSmallColimits.{0} isTop := by
  refine ⟨isAccessibleFunctor_of_small _, fun h => ?_⟩
  let s : Set ℕ∞ := Set.range fun n : ℕ => (n : ℕ∞)
  have hs : IsLUB s ⊤ := by
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    rw [top_le_iff, ENat.eq_top_iff_forall_ge]
    exact fun n => hb ⟨n, rfl⟩
  let i : nerve s ⟶ nerve ℕ∞ := nerveMap (Subtype.mono_coe (· ∈ s)).functor
  have hr : (Set.range fun k : (nerve s) _⦋0⦌ => nerveEquiv (i.app _ k)) = s := by
    ext x
    refine ⟨?_, fun hx => ⟨nerveEquiv.symm ⟨x, hx⟩, rfl⟩⟩
    rintro ⟨k, rfl⟩
    exact (nerveEquiv k).2
  obtain ⟨c, hc⟩ := (exists_coconeApex_eq_nerve_iff i ⊤).2 (by rw [hr]; exact hs.1)
  have h' := h (nerve s) (small_nerve_obj s) i c
    ((isColimitCocone_nerve_iff_isLUB i c).2 (by rw [hr, hc]; exact hs))
  rw [mapsToColimit_nerve_iff_isLUB] at h'
  have hF : nerveEquiv (isTop.app _ (coconeApex c)) ≤ False := h'.2 (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨n, hn⟩ := (nerveEquiv k).2
    exact fun hk => ENat.natCast_ne_top n (hn.trans hk))
  exact hF (show nerveEquiv (coconeApex c) = ⊤ from hc)

/-- The successor of the ordinals of the small universe. -/
noncomputable def successor : nerve Ordinal.{0} ⟶ nerve Ordinal.{0} :=
  nerveMap (Monotone.functor (f := fun o : Ordinal.{0} => Order.succ o)
    fun _ _ h => Order.succ_le_succ h)

/-- Non-example in the setting of the source, small meaning the first universe and large the
second: at every regular cardinal the successor fails at the initial ordinal of that cardinal,
the least upper bound of the smaller ordinals. -/
theorem not_isAccessibleFunctor_successor : ¬ IsAccessibleFunctor.{0} successor := by
  rw [isAccessibleFunctor_nerve_iff]
  rintro ⟨κ, hκ, h⟩
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
  have hlub : IsLUB (Set.Iio κ.ord) κ.ord :=
    ⟨fun x hx => le_of_lt hx, fun b hb => not_lt.1 fun hlt =>
      absurd (hb (show Order.succ b ∈ Set.Iio κ.ord from hlim.succ_lt hlt))
        (not_le.2 (Order.lt_succ b))⟩
  have h' := h (Set.Iio κ.ord) κ.ord inferInstance (fun T hT hTκ => ?_) hlub
  · have hle : onElements successor κ.ord ≤ κ.ord := h'.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hlim.succ_lt hx).le)
    exact absurd hle (not_le.2 (Order.lt_succ κ.ord))
  · have : Small.{0} T := small_of_injective (f := fun t : T => (⟨t.1, hT t.2⟩ : Set.Iio κ.ord))
      fun a b e => Subtype.ext (congrArg (fun z : Set.Iio κ.ord => z.1) e)
    let g : Shrink.{0} T → Ordinal.{0} := fun t => ((equivShrink T).symm t).1
    refine ⟨⨆ t, g t, Ordinal.iSup_lt_of_lt_cof ?_ fun t => hT ((equivShrink T).symm t).2,
      fun x hx => ?_⟩
    · rw [hκ.cof_ord]
      exact (hasCardinalLT_iff_cardinal_mk_lt _ _).1
        ((hasCardinalLT_iff_of_equiv (equivShrink.{0} T) κ).1 hTκ)
    · have := Ordinal.le_iSup g (equivShrink T ⟨x, hx⟩)
      simpa [g] using this

end InfinityCat.AccessibleFunctorSanity
