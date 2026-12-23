import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.Placing
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SymmetricVanishing

/-!
# Sharing the feet of a removed component with a kept one

Le, Murakami and Ohtsuki's Proposition 3.3 with one component kept: a linear map out of the
diagrams that kills the diagrams with fewer than `2 n` legs at a site `a` of the skeleton, and
kills every sum over all pairings of `2 n + 2` legs, does not see the legs of `a` shared in all
ways with another site `b` of the skeleton.

## Main results

* `SkeinStructure.NullType.sum_share_eq_self`: the sum over all shares.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

attribute [local instance] LeggedGraph.LegPairing.fintype

variable {R : Type} [CommRing R] [Algebra ℚ R] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} {a b : S}

/-- `F` kills the sums over all pairings of `2 n + 2` legs, a circle counting as `-2n`, however
the other legs are placed on the sites. -/
def KillsPairings (n : ℕ) (F : TangleSpace R κ →ₗ[R] M) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (p : Placing S L)
    (u : LeggedSpace R (Fin (2 * n + 2) ⊕ L)),
    F (p.classOn R κ ((Space.legged R L).symm
      (joinAllPairings R (Fin (2 * n + 2)) L (-(2 * n : R)) u))) = 0

variable {L : Type} [Fintype L] [DecidableEq L]

variable (R κ) in
/-- The sum over the shares of the legs at `a` that move some leg to `b`. -/
def properShareSum (p : Placing S L) (hab : a ≠ b) : Space R L →ₗ[R] TangleSpace R κ :=
  ∑ T ∈ (p.legs a).toFinset.powerset.filter (·.Nonempty), (p.share hab T).classOn R κ

omit [Algebra ℚ R] in
/-- The sum over the proper shares on a class. -/
theorem properShareSum_apply (p : Placing S L) (hab : a ≠ b) (x : Space R L) :
    properShareSum R κ p hab x = ∑ T ∈ (p.legs a).toFinset.powerset.filter (·.Nonempty),
      (p.share hab T).classOn R κ x := by
  rw [properShareSum, LinearMap.sum_apply]

omit [Algebra ℚ R] in
/-- The sum over the shares does not see the names of the legs. -/
theorem properShareSum_map {N : Type} [Fintype N] [DecidableEq N] (p : Placing S L)
    (hab : a ≠ b) (e : L ≃ N) (x : Space R L) :
    properShareSum R κ (p.map e) hab (Space.relabelLegs R e x) =
      properShareSum R κ p hab x := by
  rw [properShareSum_apply, properShareSum_apply]
  refine (Finset.sum_equiv e.finsetCongr
    (fun T => ?_) fun T _ => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, List.mem_toFinset,
      Equiv.finsetCongr_apply, Finset.map_nonempty, Finset.mem_map_equiv]
    refine and_congr_left fun _ => ⟨fun h z hz => List.mem_map.2 ⟨e.symm z, h hz, by simp⟩,
      fun h z hz => ?_⟩
    obtain ⟨w, hw, he⟩ := List.mem_map.1 (h (x := e z) (by simpa using hz))
    exact e.injective he ▸ hw
  · rw [Equiv.finsetCongr_apply, ← Placing.map_share, Placing.classOn_map_relabelLegs]

omit [Algebra ℚ R] in
/-- Exchanging two neighbours at `a` changes the sum over the shares by that of the placing
with the two merged. -/
theorem properShareSum_sub_swap (p : Placing S L) (hab : a ≠ b)
    (hκa : κ a = SiteKind.interval ∨ κ a = SiteKind.circle)
    (hκb : κ b = SiteKind.interval ∨ κ b = SiteKind.circle) {l₁ l₂ : List L} {x y : L}
    (hxy : x ≠ y) (hl : p.legs a = l₁ ++ x :: y :: l₂) {V : Type} [Fintype V] [DecidableEq V]
    (G : Diagram V L) (h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)) :
    properShareSum R κ p hab (G.cls R) -
        properShareSum R κ (p.map (Equiv.swap x y)) hab (G.cls R) =
      properShareSum R κ (p.fuse y) hab (((p.diagram G h).fuse x y hxy).graph.cls R) := by
  have hx : x ∈ p.legs a := by simp [hl]
  have hy : y ∈ p.legs a := by simp [hl]
  have hnd := p.legs_nodup a
  rw [hl] at hnd
  have hoff : ∀ {l : List L}, x ∉ l → y ∉ l → l.map (Equiv.swap x y) = l := fun {l} h₁ h₂ =>
    TangleDiagram.map_eq_self fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (e ▸ hz)) fun e => h₂ (e ▸ hz)
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
  have hl₁ : x ∉ l₁ ∧ y ∉ l₁ :=
    ⟨fun h' => hnd.2.2 x h' x (Or.inl rfl) rfl, fun h' => hnd.2.2 y h' y (Or.inr (Or.inl rfl)) rfl⟩
  have hl₂ : x ∉ l₂ ∧ y ∉ l₂ := ⟨fun h' => hnd.2.1.1 (Or.inr h'), hnd.2.1.2.1⟩
  have hmapa : (p.map (Equiv.swap x y)).legs a = l₁ ++ y :: x :: l₂ := by
    change (p.legs a).map _ = _
    rw [hl, List.map_append, List.map_cons, List.map_cons, hoff hl₁.1 hl₁.2, hoff hl₂.1 hl₂.2,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hmap : ∀ t, t ≠ a → (p.map (Equiv.swap x y)).legs t = p.legs t := fun t ht =>
    hoff (fun h' => p.legs_disjoint t a ht h' hx) fun h' => p.legs_disjoint t a ht h' hy
  have hset : ((p.map (Equiv.swap x y)).legs a).toFinset = (p.legs a).toFinset := by
    rw [hmapa, hl]
    ext z
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  -- shares that separate the two legs are the same before and after
  have heq : ∀ T : Finset L, ¬(x ∈ T ↔ y ∈ T) →
      (p.map (Equiv.swap x y)).share hab T = p.share hab T := by
    intro T hT
    refine Placing.ext fun t => ?_
    rcases eq_or_ne t a with rfl | hta
    · rw [Placing.share_legs_left, Placing.share_legs_left, hmapa, hl]
      by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T <;> simp_all
    rcases eq_or_ne t b with rfl | htb
    · rw [Placing.share_legs_right, Placing.share_legs_right, hmapa, hl, hmap t hta]
      by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T <;> simp_all
    · rw [Placing.share_legs_of_ne _ _ _ hta htb, Placing.share_legs_of_ne _ _ _ hta htb,
        hmap t hta]
  -- the others differ by the share of the merged placing
  have hstu : ∀ T : Finset L, (x ∈ T ↔ y ∈ T) →
      (p.share hab T).classOn R κ (G.cls R) -
          ((p.map (Equiv.swap x y)).share hab T).classOn R κ (G.cls R) =
        ((p.fuse y).share hab (T.subtype (· ≠ y))).classOn R κ
          (((p.diagram G h).fuse x y hxy).graph.cls R) := by
    intro T hT
    have hTmap : T.map (Equiv.swap x y).toEmbedding = T := by
      ext z
      simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have hm : (p.map (Equiv.swap x y)).share hab T = (p.share hab T).map (Equiv.swap x y) := by
      rw [Placing.map_share, hTmap]
    rw [hm, ← Placing.fuse_share]
    by_cases hxT : x ∈ T
    · refine (p.share hab T).classOn_sub_classOn_swap R κ G h hκb
        (l₁ := l₁.filter (· ∈ T)) (l₂ := l₂.filter (· ∈ T) ++ p.legs b) hxy ?_
      simp [Placing.share_legs_right, hl, hxT, hT.1 hxT]
    · refine (p.share hab T).classOn_sub_classOn_swap R κ G h hκa
        (l₁ := l₁.filter (· ∉ T)) (l₂ := l₂.filter (· ∉ T)) hxy ?_
      have hyT : y ∉ T := fun h' => hxT (hT.2 h')
      simp [Placing.share_legs_left, hl, hxT, hyT]
  refine Eq.trans ?_ (properShareSum_apply (p.fuse y) hab _).symm
  rw [properShareSum_apply, properShareSum_apply, hset, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_of_ne (p := fun T => x ∈ T ↔ y ∈ T)
      fun T _ hne => not_imp_comm.1 (fun hT => by rw [heq T hT, sub_self]) hne]
  have hmem : ∀ (z : L), z ≠ y → ∀ (hz : z ∈ p.legs a),
      ∃ hzy : z ≠ y, (⟨z, hzy⟩ : {l : L // l ≠ y}) ∈ (p.fuse y).legs a := fun z hzy hz =>
    ⟨hzy, List.mem_filterMap.2 ⟨z, hz, by simp [hzy]⟩⟩
  have hmem' : ∀ (z : {l : L // l ≠ y}), z ∈ (p.fuse y).legs a → z.1 ∈ p.legs a := fun z hz => by
    have := List.mem_map_of_mem (f := Subtype.val) hz
    rw [Placing.map_val_fuse_legs] at this
    exact List.mem_of_mem_filter this
  refine Finset.sum_bij' (fun T _ => T.subtype (· ≠ y))
    (fun T _ => if ⟨x, hxy⟩ ∈ T then insert y (T.map (Function.Embedding.subtype _))
      else T.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    obtain ⟨⟨hsub, z, hz⟩, hiff⟩ := hT
    refine ⟨fun w hw => List.mem_toFinset.2
      (hmem w.1 w.2 (List.mem_toFinset.1 (hsub (Finset.mem_subtype.1 hw)))).2, ?_⟩
    by_cases hzy : z = y
    · exact ⟨⟨x, hxy⟩, Finset.mem_subtype.2 (hiff.2 (hzy ▸ hz))⟩
    · exact ⟨⟨z, hzy⟩, Finset.mem_subtype.2 hz⟩
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    obtain ⟨hsub, ⟨z, hz⟩⟩ := hT
    have hsub' : T.map (Function.Embedding.subtype _) ⊆ (p.legs a).toFinset := fun w hw => by
      obtain ⟨w', hw', rfl⟩ := Finset.mem_map.1 hw
      exact List.mem_toFinset.2 (hmem' w' (List.mem_toFinset.1 (hsub hw')))
    have hyT : y ∉ T.map (Function.Embedding.subtype _) := by simp
    split_ifs with hxT
    · exact ⟨⟨Finset.insert_subset (List.mem_toFinset.2 hy) hsub',
          ⟨y, Finset.mem_insert_self _ _⟩⟩,
        by simp [hxT, hxy]⟩
    · exact ⟨⟨hsub', ⟨z.1, Finset.mem_map_of_mem _ hz⟩⟩, by simp [hxT, hxy]⟩
  · intro T hT
    simp only [Finset.mem_filter] at hT
    ext z
    by_cases hzy : z = y
    · subst hzy
      split_ifs with hxT <;> simp_all
    · split_ifs <;> simp [hzy]
  · intro T _
    ext ⟨z, hz⟩
    split_ifs <;> simp [hz]
  · intro T hT
    exact hstu T (Finset.mem_filter.1 hT).2

variable {F : TangleSpace R κ →ₗ[R] M}

/-- **The proper shares vanish**: a map that kills the diagrams with fewer than `2 n` legs at `a`
and all sums over pairings of `2 n + 2` legs kills the sum over the shares that move some leg
from `a` to `b`. -/
theorem map_properShareSum_eq_zero (hab : a ≠ b)
    (hκa : κ a = SiteKind.interval ∨ κ a = SiteKind.circle)
    (hκb : κ b = SiteKind.interval ∨ κ b = SiteKind.circle)
    (hsmall : ∀ D : TangleDiagram S, D.numLegs a < 2 * n → F (TangleSpace.of R κ D) = 0)
    (hP : KillsPairings n F) :
    ∀ (m : ℕ) (L : Type) [Fintype L] [DecidableEq L] (p : Placing S L), (p.legs a).length = m →
      ∀ x, F (properShareSum R κ p hab x) = 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro L _ _ p hp x
    rw [properShareSum_apply, List.eq_nil_of_length_eq_zero hp, map_sum]
    refine Finset.sum_eq_zero fun T hT => ?_
    simp only [List.toFinset_nil, Finset.powerset_empty, Finset.mem_filter,
      Finset.mem_singleton] at hT
    exact absurd hT.1 hT.2.ne_empty
  | succ m ih =>
    intro L _ _ p hp
    rcases le_or_gt (m + 1) (2 * n) with hle | hgt
    · suffices h : ∀ T ∈ (p.legs a).toFinset.powerset.filter (·.Nonempty),
          F ∘ₗ (p.share hab T).classOn R κ = 0 by
        intro x
        rw [properShareSum_apply, map_sum]
        exact Finset.sum_eq_zero fun T hT => LinearMap.congr_fun (h T hT) x
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      obtain ⟨hsub, z, hz⟩ := hT
      refine Space.hom_ext fun k G => ?_
      rw [LinearMap.comp_apply, LinearMap.zero_apply, ← Diagram.cls_fin, Placing.classOn_cls]
      split_ifs with hG
      · refine hsmall _ ?_
        change ((p.share hab T).legs a).length < _
        rw [Placing.share_legs_left]
        have : ((p.legs a).filter (· ∉ T)).length < (p.legs a).length :=
          List.length_filter_lt_length_iff_exists.2
            ⟨z, List.mem_toFinset.1 (hsub hz), by simp [hz]⟩
        omega
      · exact map_zero F
    -- more than `2 n` legs: symmetric in them
    have hswap : ∀ {l₁ l₂ : List L} {x y : L}, p.legs a = l₁ ++ x :: y :: l₂ → x ≠ y → ∀ z,
        F (properShareSum R κ p hab (Space.relabelLegs R (Equiv.swap x y) z)) =
          F (properShareSum R κ p hab z) := by
      intro l₁ l₂ x y hl hxy z
      have hp' : (p.map (Equiv.swap x y)).map (Equiv.swap x y) = p :=
        Placing.ext fun s => by simp [Placing.map, Function.comp_def]
      have e : ∀ z, properShareSum R κ p hab (Space.relabelLegs R (Equiv.swap x y) z) =
          properShareSum R κ (p.map (Equiv.swap x y)) hab z := fun z => by
        conv_lhs => rw [← hp']
        exact properShareSum_map _ _ _ _
      rw [e, eq_comm, ← sub_eq_zero, ← map_sub]
      refine LinearMap.congr_fun (f := F ∘ₗ (properShareSum R κ p hab -
        properShareSum R κ (p.map (Equiv.swap x y)) hab)) (g := 0)
        (Space.hom_ext fun k G => ?_) z
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, ← Diagram.cls_fin]
      by_cases hG : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)
      · rw [properShareSum_sub_swap p hab hκa hκb hxy hl G hG]
        refine ih _ (p.fuse y) ?_ _
        have h1 := congrArg List.length (p.map_val_fuse_legs y a)
        rw [List.length_map] at h1
        have hy : y ∉ l₁ ++ x :: l₂ := by
          have hnd := p.legs_nodup a
          rw [hl] at hnd
          simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
          simp only [List.mem_append, List.mem_cons, not_or]
          exact ⟨fun h' => hnd.2.2 y h' y (Or.inr (Or.inl rfl)) rfl, hxy.symm, hnd.2.1.2.1⟩
        have h2 : (p.legs a).filter (· ≠ y) = l₁ ++ x :: l₂ := by
          simp only [List.mem_append, List.mem_cons, not_or] at hy
          rw [hl, List.filter_append, List.filter_cons, List.filter_cons,
            List.filter_eq_self.2 fun w hw => by simpa using fun e : w = y => hy.1 (e ▸ hw),
            List.filter_eq_self.2 fun w hw => by simpa using fun e : w = y => hy.2.2 (e ▸ hw)]
          simp [hxy]
        rw [h1, h2]
        have h3 := congrArg List.length hl
        simp only [List.length_append, List.length_cons] at h3 ⊢
        omega
      · rw [properShareSum_apply, properShareSum_apply,
          Finset.sum_eq_zero fun T _ => by rw [Placing.classOn_cls, dif_neg hG],
          Finset.sum_eq_zero fun T _ => by rw [Placing.classOn_cls, dif_neg hG], sub_zero,
          map_zero]
    let g : Fin (m + 1) ≃ {l // l ∈ p.legs a} :=
      (finCongr hp.symm).trans (List.Nodup.getEquiv _ (p.legs_nodup a))
    let e : Fin (m + 1) ⊕ {l // l ∉ p.legs a} ≃ L :=
      (g.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
    have hg : ∀ i : Fin (m + 1), e (Sum.inl i) = (p.legs a)[(i : ℕ)]'(by omega) :=
      fun i => rfl
    let Ψ : LeggedSpace R (Fin (m + 1) ⊕ {l // l ∉ p.legs a}) →ₗ[R] M :=
      F ∘ₗ properShareSum R κ p hab ∘ₗ (Space.legged R L).symm.toLinearMap ∘ₗ mapLegsCls R e
    have hΨ : Ψ = 0 := by
      refine eq_zero_of_symmetric n (-(2 * n : R)) (by simpa using hgt) Ψ (fun π => ?_) fun u => ?_
      · let H : Submonoid (Equiv.Perm (Fin (m + 1))) :=
          { carrier := {π | ∀ u, Ψ (mapLegsCls R (π.sumCongr (Equiv.refl _)) u) = Ψ u}
            one_mem' := fun u => by
              rw [show (1 : Equiv.Perm (Fin (m + 1))).sumCongr (Equiv.refl _) = Equiv.refl _ by
                ext (w | w) <;> rfl, mapLegsCls_refl]
            mul_mem' := fun {π σ} hπ hσ u => by
              rw [show (π * σ).sumCongr (Equiv.refl {l // l ∉ p.legs a}) =
                (σ.sumCongr (Equiv.refl _)).trans (π.sumCongr (Equiv.refl _)) by
                  ext (w | w) <;> rfl, ← mapLegsCls_trans, hπ, hσ] }
        suffices h : π ∈ H from h
        refine (Equiv.Perm.mclosure_swap_castSucc_succ m ▸ Submonoid.closure_le.2 ?_ :
          (⊤ : Submonoid _) ≤ H) (Submonoid.mem_top π)
        rintro _ ⟨q, rfl⟩ u
        obtain ⟨l₁, l₂, hl⟩ : ∃ l₁ l₂, p.legs a =
            l₁ ++ e (Sum.inl q.castSucc) :: e (Sum.inl q.succ) :: l₂ := by
          refine ⟨(p.legs a).take q, (p.legs a).drop (q + 2), ?_⟩
          rw [hg, hg]
          simp only [Fin.val_castSucc, Fin.val_succ]
          rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]
        have hne : e (Sum.inl q.castSucc) ≠ e (Sum.inl q.succ) := fun h => by
          have := Sum.inl_injective (e.injective h)
          simp [Fin.ext_iff] at this
        have key := hswap hl hne ((Space.legged R L).symm (mapLegsCls R e u))
        simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
        refine Eq.trans ?_ key
        congr 2
        apply (Space.legged R L).injective
        rw [LinearEquiv.apply_symm_apply, Space.legged_relabelLegs, LinearEquiv.apply_symm_apply,
          mapLegsCls_trans, mapLegsCls_trans]
        refine congrArg (fun ε => mapLegsCls R ε u) (Equiv.ext fun w => ?_)
        rcases w with w | w
        · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
          exact (e.injective.comp Sum.inl_injective).swap_apply _ _ w |>.symm
        · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
          exact (Equiv.swap_apply_of_ne_of_ne (fun h => by simpa using e.injective h)
            fun h => by simpa using e.injective h).symm
      · simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [← joinAllPairings_mapLegsCls _ (Equiv.refl _) e, properShareSum_apply, map_sum]
        exact Finset.sum_eq_zero fun T _ => hP L _ _
    intro x
    have := LinearMap.congr_fun hΨ (mapLegsCls R e.symm (Space.legged R L x))
    simpa only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, mapLegsCls_trans,
      Equiv.symm_trans_self, mapLegsCls_refl, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply] using this

/-- **All shares add up to the diagram** (Le, Murakami and Ohtsuki, Proposition 3.3, one
component kept). -/
theorem sum_share_eq_self (hab : a ≠ b)
    (hκa : κ a = SiteKind.interval ∨ κ a = SiteKind.circle)
    (hκb : κ b = SiteKind.interval ∨ κ b = SiteKind.circle)
    (hsmall : ∀ D : TangleDiagram S, D.numLegs a < 2 * n → F (TangleSpace.of R κ D) = 0)
    (hP : KillsPairings n F) (p : Placing S L) (x : Space R L) :
    ∑ T ∈ (p.legs a).toFinset.powerset, F ((p.share hab T).classOn R κ x) =
      F (p.classOn R κ x) := by
  classical
  have h := map_properShareSum_eq_zero hab hκa hκb hsmall hP _ L p rfl x
  rw [properShareSum_apply, map_sum] at h
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun T : Finset L => T.Nonempty), h, zero_add]
  simp [Finset.filter_eq', Finset.not_nonempty_iff_eq_empty, Placing.share_empty]

end SkeinStructure.NullType

end
