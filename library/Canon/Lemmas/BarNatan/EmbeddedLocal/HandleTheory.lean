/-
Dotted cobordisms with classes in a group on which a handle acts.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Collar
import Canon.Lemmas.BarNatan.EmbeddedLocal.Degree
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ClosedPart
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LiddedCobordism

/-!
# Handle theories

A dot on a cobordism stands for a tube from its place to a fixed component, and the operator `h` for
a handle on this component.  With these readings the dotted cobordisms satisfy the sphere relations
and a neck-cutting relation with a third term.  A handle theory consists of classes of the dotted
cobordisms between two curves, in an abelian group on which an operator `h` acts, with these
properties.

All relations are homogeneous.  So, in each degree, the classes modulo those with a handle form a
local theory, in which surfaces closed off by lids span.  By induction on the degree these surfaces,
with any number of handles, span the whole group.

## Main definitions and results

* `RefinedNotions.EmbeddedLocal.HandleTheory P O₁ O₂ V`: the classes and their relations.
* `RefinedNotions.EmbeddedLocal.HandleTheory.localTheory`: the local theory.
* `RefinedNotions.EmbeddedLocal.HandleTheory.exists_lidded`: the surfaces that span the group.
-/

open Set Manifold BarNatan BarNatan.CylinderCobordism ComparisonTheorems.WehrliEmbedded

noncomputable section

namespace RefinedNotions.EmbeddedLocal

open FurtherNotions.AnnularCobordism

/-- A dotted cobordism has points inside near its points that are not over the circle. -/
theorem exists_mem_interior {P O₁ O₂ : Set ℂ} (W : DecoratedCobordism P O₁ O₂) {a : ℂ × ℝ}
    (ha : a ∈ W.surface) (hn : ‖a.1‖ < 1) :
    ∃ r ∈ connectedComponentIn W.surface a, r ∈ interior solidCylinder := by
  obtain ⟨ε, hε, hε1, h0, h1, -⟩ := W.exists_levels
  rw [interior_solidCylinder]
  obtain ⟨z, t⟩ := a
  have hz := mem_ball_zero_iff.2 hn
  have key : ∀ {s c d : ℝ}, s ∈ Icc c d → t ∈ Icc c d → (∀ u ∈ Icc c d, (z, u) ∈ W.surface) →
      (z, s) ∈ connectedComponentIn W.surface (z, t) := fun {s c d} hs ht h =>
    (isPreconnected_singleton.prod isPreconnected_Icc).subset_connectedComponentIn
      (s := {z} ×ˢ Icc c d) ⟨rfl, ht⟩ (by
        rintro ⟨_, u⟩ ⟨rfl, hu⟩
        exact h u hu) ⟨rfl, hs⟩
  have ht := (W.surface_subset ha).2
  rcases ht.1.eq_or_lt with rfl | ht0
  · have hz' := (h0 z 0 le_rfl hε.le).1 ha
    exact ⟨(z, ε), key (c := 0) (d := ε) ⟨hε.le, le_rfl⟩ ⟨le_rfl, hε.le⟩ fun u hu =>
      (h0 z u hu.1 hu.2).2 hz', hz, hε, hε1⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · have hz' := (h1 z 1 (by linarith) le_rfl).1 ha
    exact ⟨(z, 1 - ε), key (c := 1 - ε) (d := 1) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      fun u hu => (h1 z u hu.1 hu.2).2 hz', hz, by linarith, by linarith⟩
  · exact ⟨_, mem_connectedComponentIn ha, hz, ht0, ht1⟩

/-- Classes of the dotted cobordisms from the curve `O₁` to the curve `O₂`, in a group on which the
operator `handle` acts, such that the sphere relations hold, a neck may be cut, and a dot on the
component of the point `base` is a handle. -/
structure HandleTheory (P O₁ O₂ : Set ℂ) (V : Type*) [AddCommGroup V] where
  /-- The class of a dotted cobordism. -/
  cls : DecoratedCobordism P O₁ O₂ → V
  /-- A handle on the component of `base`. -/
  handle : V →+ V
  /-- A common point of all cobordisms. -/
  base : ℂ × ℝ
  norm_base : ‖base.1‖ < 1
  base_mem : ∀ W : DecoratedCobordism P O₁ O₂, base ∈ W.surface
  cls_eq_of_isotopy : ∀ {W W' : DecoratedCobordism P O₁ O₂} {Θ : ℝ → ℂ × ℝ → ℂ × ℝ},
    IsSupportedFamily (interior solidCylinder) Θ → Θ 1 '' W.surface = W'.surface →
      Θ 1 '' W.dots = W'.dots → cls W = cls W'
  cls_eq_of_boundaryIsotopic : ∀ {W W' : DecoratedCobordism P O₁ O₂}, W.dots = ∅ → W'.dots = ∅ →
    EmbeddedCob3.BoundaryIsotopic W.surface W'.surface → cls W = cls W'
  cls_add_handle_of_neck : ∀ {W W₀ W₁ W₂ : DecoratedCobordism P O₁ O₂} {e : ℂ × ℝ → ℂ × ℝ}
    {p q : ℂ × ℝ}, IsWindow (interior solidCylinder) e → 0 < p.2 → q.2 < 0 →
      W.LooksLike e neck ∅ → W₀.LooksLike e caps ∅ → W₁.LooksLike e caps {p} →
        W₂.LooksLike e caps {q} → W.AgreeOff W₀ e → W.AgreeOff W₁ e → W.AgreeOff W₂ e →
          cls W + handle (cls W₀) = cls W₁ + cls W₂
  cls_eq_zero_of_sphere : ∀ {W : DecoratedCobordism P O₁ O₂} {e : ℂ × ℝ → ℂ × ℝ},
    IsWindow (interior solidCylinder) e → W.LooksLike e sphere ∅ → cls W = 0
  cls_eq_of_dottedSphere : ∀ {W W' : DecoratedCobordism P O₁ O₂} {e : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ},
    IsWindow (interior solidCylinder) e → W.LooksLike e sphere {p} → W'.LooksLike e ∅ ∅ →
      W.AgreeOff W' e → cls W = cls W'
  cls_eq_handle_of_base : ∀ {W W' : DecoratedCobordism P O₁ O₂} {p : ℂ × ℝ},
    W.surface = W'.surface → W.dots = insert p W'.dots → p ∉ W'.dots →
      p ∈ connectedComponentIn W.surface base → cls W = handle (cls W')
  cls_mem_closure : ∀ W : DecoratedCobordism P O₁ O₂,
    cls W ∈ AddSubgroup.closure {v | ∃ U, U.dots = ∅ ∧ degree U = degree W ∧ cls U = v}
  cls_eq_zero_of_hasSphereComponent : ∀ {W : DecoratedCobordism P O₁ O₂}, W.dots = ∅ →
    EmbeddedCob3.HasSphereComponent W.surface → cls W = 0

namespace HandleTheory

variable {P O₁ O₂ : Set ℂ} {V : Type*} [AddCommGroup V] (T : HandleTheory P O₁ O₂ V)

/-- The combinations, with a handle, of the cobordisms without dots of degree `n`. -/
def withHandle (n : ℤ) : AddSubgroup V :=
  (AddSubgroup.closure {v | ∃ U, U.dots = ∅ ∧ degree U = n ∧ T.cls U = v}).map T.handle

variable {T}

/-- A dotted cobordism with a handle. -/
theorem handle_mem_withHandle {W : DecoratedCobordism P O₁ O₂} {n : ℤ} (h : degree W = n) :
    T.handle (T.cls W) ∈ T.withHandle n :=
  AddSubgroup.mem_map_of_mem T.handle (h ▸ T.cls_mem_closure W)

variable (T)

/-- **The local theory of a handle theory.**  In each degree, the classes are taken modulo those of
the same degree with a handle. -/
def localTheory : LocalTheory (interior solidCylinder) (DecoratedCobordism P O₁ O₂)
    (∀ n : ℤ, V ⧸ T.withHandle (n + 2)) where
  carrier := DecoratedCobordism.surface
  dots := DecoratedCobordism.dots
  cls W n := if degree W = n then QuotientAddGroup.mk (T.cls W) else 0
  isOpen := isOpen_interior
  ext := DecoratedCobordism.ext
  isClosed W := W.isCobordism.2.2.1.isClosed
  isSurfaceAt W p hp hp' := isSurfaceAt_of_isNeatSurface W.isCobordism.2.2.2.2.1 hp hp'
  finite_dots := DecoratedCobordism.finite_dots
  dots_subset := DecoratedCobordism.dots_subset
  exists_change := DecoratedCobordism.exists_change
  cls_eq_of_isotopy {W W' Θ} hΘ hW hD := by
    rw [degree_eq_of_isSupportedFamily hΘ hW hD, T.cls_eq_of_isotopy hΘ hW hD]
  cls_eq_add_of_neck {W W₁ W₂ e p q} he hp hq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 := by
    have he' := he.isOpenEmbedding
    have hd₁ : degree W₁ = degree W := by
      rw [degree_caps he' ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h7, h8⟩, ncard_singleton]
      push_cast
      ring
    have hd₂ : degree W₂ = degree W := by
      rw [degree_caps he' ⟨h1, h2⟩ ⟨h5, h6⟩ ⟨h9, h10⟩, ncard_singleton]
      push_cast
      ring
    -- the caps without dots
    let W₀ : DecoratedCobordism P O₁ O₂ := { W₁ with
      dots := W₁.dots \ range e
      finite_dots := W₁.finite_dots.sdiff
      dots_subset := sdiff_subset.trans W₁.dots_subset }
    have h0 : W₀.LooksLike e caps ∅ := ⟨h3, preimage_eq_empty disjoint_sdiff_left⟩
    have h0' : W.AgreeOff W₀ e := ⟨h7, h8.trans sdiff_idem.symm⟩
    have hd₀ := degree_caps he' ⟨h1, h2⟩ h0 h0'
    funext n
    rw [Pi.add_apply, hd₁, hd₂]
    split_ifs with hn
    · rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq, ← T.cls_add_handle_of_neck he hp hq
        ⟨h1, h2⟩ h0 ⟨h3, h4⟩ ⟨h5, h6⟩ h0' ⟨h7, h8⟩ ⟨h9, h10⟩, neg_add_cancel_left]
      exact handle_mem_withHandle (by rw [hd₀, hn, ncard_empty]; simp)
    · rw [add_zero]
  cls_eq_zero_of_sphere {W e} he h1 h2 := by
    rw [T.cls_eq_zero_of_sphere he ⟨h1, h2⟩]
    funext n
    simp
  cls_eq_of_dottedSphere {W W' e p} he h1 h2 h3 h4 h5 h6 := by
    rw [T.cls_eq_of_dottedSphere he ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩,
      degree_sphere he.isOpenEmbedding ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩, ncard_singleton]
    simp

variable {T}

/-- With a dot on the component of `base` the class is zero. -/
theorem localTheory_cls_eq_zero {W : DecoratedCobordism P O₁ O₂} {p : ℂ × ℝ} (hp : p ∈ W.dots)
    (hpb : p ∈ connectedComponentIn W.surface T.base) : T.localTheory.cls W = 0 := by
  let W' : DecoratedCobordism P O₁ O₂ := { W with
    dots := W.dots \ {p}
    finite_dots := W.finite_dots.sdiff
    dots_subset := sdiff_subset.trans W.dots_subset }
  have h : W.dots = insert p W'.dots := by
    rw [insert_sdiff_singleton, insert_eq_of_mem hp]
  have hp' : p ∉ W'.dots := fun h => h.2 rfl
  have hd := degree_of_dots_eq_insert (W := W) (W' := W') rfl h hp'
  funext n
  show (if degree W = n then QuotientAddGroup.mk (T.cls W) else 0) = (0 : V ⧸ _)
  split_ifs with hn
  · rw [QuotientAddGroup.eq_zero_iff, T.cls_eq_handle_of_base (W := W) (W' := W') rfl h hp' hpb]
    exact handle_mem_withHandle (by omega)
  · rfl

variable (T)

/-- The component of `base` has a connected part inside the cylinder with infinitely many points. -/
theorem exists_part (W : DecoratedCobordism P O₁ O₂) :
    ∃ A ⊆ W.surface ∩ interior solidCylinder, IsPreconnected A ∧ A.Infinite ∧
      A ⊆ connectedComponentIn W.surface T.base := by
  obtain ⟨a, hab, hai⟩ := exists_mem_interior W (T.base_mem W) T.norm_base
  have ha := connectedComponentIn_subset _ _ hab
  obtain ⟨e, he, he0, hpl⟩ := exists_planeWindow
    (T.localTheory.isSurfaceAt W a ha hai) ha isOpen_interior hai
  have hpre : IsPreconnected (e '' {q | q.2 = 0}) := by
    refine IsPreconnected.image ?_ e he.contDiff.continuous.continuousOn
    have : {q : ℂ × ℝ | q.2 = 0} = univ ×ˢ {0} := by ext q; simp
    rw [this]
    exact isPreconnected_univ.prod isPreconnected_singleton
  have hsub : e '' {q | q.2 = 0} ⊆ W.surface := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hpl q).2 hq
  refine ⟨e '' {q | q.2 = 0}, fun x hx => ⟨hsub hx, ?_⟩, hpre, ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := hx
    exact he.range_subset (mem_range_self q)
  · refine Infinite.image he.injective.injOn ?_
    exact (infinite_univ (α := ℂ)).image (f := fun z => (z, (0 : ℝ))) (fun z _ w _ h =>
      congrArg Prod.fst h) |>.mono (by rintro _ ⟨z, -, rfl⟩; rfl)
  · rw [connectedComponentIn_eq hab]
    exact hpre.subset_connectedComponentIn ⟨0, rfl, he0⟩ hsub

/-- A sphere with two or more dots beside a surface gives zero. -/
theorem localTheory_cls_eq_zero_of_sphere {E U : DecoratedCobordism P O₁ O₂} {e : ℂ × ℝ → ℂ × ℝ}
    {n : ℕ} (h : T.localTheory.AddsSphere E e (n + 2) U) : T.localTheory.cls U = 0 := by
  obtain ⟨A, hA, hAc, hAi, hAb⟩ := T.exists_part E
  obtain ⟨x, hx, hxE⟩ := hAi.exists_notMem_finite E.finite_dots
  obtain ⟨y, hy, hyE⟩ := hAi.exists_notMem_finite (E.finite_dots.insert x)
  rw [mem_insert_iff, not_or] at hyE
  let W : DecoratedCobordism P O₁ O₂ := { E with
    dots := insert y (insert x E.dots)
    finite_dots := (E.finite_dots.insert x).insert y
    dots_subset := insert_subset (hA hy) (insert_subset (hA hx) E.dots_subset) }
  obtain ⟨U', hU'⟩ := LocalTheory.exists_addsSphere (L := T.localTheory) (W := W) h.isWindow
    h.disjoint n
  rw [← hU'.cls_eq_of_pair isConnected_interior_solidCylinder.isPreconnected h rfl hAc hA hx hy
    (Ne.symm hyE.1) hxE hyE.2 rfl]
  obtain ⟨D, -, -, hD⟩ := hU'.exists_dots
  refine localTheory_cls_eq_zero (p := x) (hD.superset (Or.inl (Or.inr (Or.inl rfl))))
    (connectedComponentIn_mono _ ?_ (hAb hx))
  exact subset_union_left.trans hU'.carrier_eq.superset

/-- **Surfaces of lids span.**  Between two curves there is a surface whose components are
contractible, with a marked part in each component, such that the class of every dotted cobordism is
a combination of the classes of this surface, where each marked part carries at most one dot, with
any number of handles. -/
theorem exists_lidded (X₀ : DecoratedCobordism P O₁ O₂) :
    ∃ (ι : Type) (A : Set (ℂ × ℝ)) (D : ι → Set (ℂ × ℝ)) (x : ι → ℂ × ℝ)
      (E : Set ι → DecoratedCobordism P O₁ O₂), (∀ i, IsPreconnected (D i)) ∧ (∀ i, D i ⊆ A) ∧
        (∀ K ∈ FurtherNotions.pieces A, ContractibleSpace K ∧ ∃! i, D i ⊆ K) ∧ (∀ i, x i ∈ D i) ∧
        (∀ s, (E s).surface = A) ∧ (∀ s, (E s).dots = x '' s) ∧
        ∀ X, T.cls X ∈ AddSubgroup.closure {v | ∃ s k, T.handle^[k] (T.cls (E s)) = v} := by
  obtain ⟨ι, A, D, x, E, h1, h2, h3, h4, h5, h6, h7⟩ :=
    T.localTheory.exists_lidded_of_isCobordism (τ := fun E _ => E) X₀.isCobordism X₀.isVertical
      fun E W b hb hc hE hoff => LocalTheory.cls_mem_of_isCompact
        isConnected_interior_solidCylinder.isPreconnected _ hb hE (fun k e U hU => by
          rcases k with _ | k
          · exact AddSubgroup.subset_closure ⟨0, hU.cls_eq.symm⟩
          · rw [T.localTheory_cls_eq_zero_of_sphere (n := 1 + 2 * k) hU]
            exact zero_mem _) hc hoff
  refine ⟨ι, A, D, x, E, h1, h2, h3, h4, h5, h6, fun X => ?_⟩
  set M := AddSubgroup.closure {v | ∃ s k, T.handle^[k] (T.cls (E s)) = v}
  have hM : M ≤ M.comap T.handle := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, k, rfl⟩
    exact AddSubgroup.subset_closure ⟨s, k + 1, Function.iterate_succ_apply' _ _ _⟩
  -- it is enough to look at cobordisms without dots
  obtain ⟨N, hN⟩ := exists_eulerCharacteristic_le X₀.isCobordism.1 X₀.isCobordism.2.1
  have key : ∀ (k : ℕ) (U : DecoratedCobordism P O₁ O₂), U.dots = ∅ → N < degree U + 2 * k →
      T.cls U ∈ M := fun k => by
    induction k with
    | zero =>
      intro U hU hk
      rw [T.cls_eq_zero_of_hasSphereComponent hU]
      · exact zero_mem M
      · by_contra h
        have := hN U.surface U.isCobordism h
        rw [degree, hU, ncard_empty] at hk
        push_cast at hk
        omega
    | succ k ih =>
      intro U hU hk
      obtain ⟨C, K, hUC, hC, hv, hK, hKi, hKX⟩ :=
        exists_boundaryIsotopic_eq_off U.isCobordism U.isVertical X₀.isCobordism X₀.isVertical
      let Y : DecoratedCobordism P O₁ O₂ := ⟨C, ∅, hC, hv, finite_empty, empty_subset _⟩
      have hd : degree Y = degree U := by
        rw [degree, degree, hU, eulerCharacteristic_eq_of_boundaryIsotopic U.surface_subset hUC]
      rw [T.cls_eq_of_boundaryIsotopic (W' := Y) hU rfl hUC]
      -- in the degree of `Y`, its class is a combination up to classes with a handle
      set Q := M.map (QuotientAddGroup.mk' (T.withHandle (degree Y + 2)))
      obtain ⟨m, hm, hmY⟩ := (AddSubgroup.closure_le (Q.comap (Pi.evalAddMonoidHom _ (degree Y)))).2
        (by
          rintro _ ⟨s, -, rfl⟩
          show (if degree (E s) = degree Y then QuotientAddGroup.mk (T.cls (E s)) else 0) ∈ Q
          split_ifs
          · exact ⟨_, AddSubgroup.subset_closure ⟨s, 0, rfl⟩, rfl⟩
          · exact zero_mem Q) (h7 Y (K ∪ X₀.dots) (hK.union X₀.finite_dots.isCompact)
            (union_subset hKi fun q hq => (X₀.dots_subset hq).2) fun q hq =>
              ⟨hKX q fun h => hq (Or.inl h), iff_of_false (notMem_empty q) fun h => hq (Or.inr h)⟩)
      have hmY' : (QuotientAddGroup.mk m : V ⧸ T.withHandle (degree Y + 2)) =
          QuotientAddGroup.mk (T.cls Y) := hmY.trans (if_pos rfl)
      have h8 : T.withHandle (degree Y + 2) ≤ M := by
        refine AddSubgroup.map_le_iff_le_comap.2 (((AddSubgroup.closure_le M).2 ?_).trans hM)
        rintro _ ⟨U', hU', hd', rfl⟩
        exact ih U' hU' (by push_cast at hk; omega)
      rw [← add_neg_cancel_left m (T.cls Y)]
      exact add_mem hm (h8 (QuotientAddGroup.eq.1 hmY'))
  refine (AddSubgroup.closure_le M).2 ?_ (T.cls_mem_closure X)
  rintro _ ⟨U, hU, -, rfl⟩
  exact key (N - degree U + 1).toNat U hU (by omega)

end HandleTheory

end RefinedNotions.EmbeddedLocal
