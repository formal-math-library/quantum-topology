import Canon.AlgebraicTopology.HigherGroupoid.Truncation
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.RepresentationTheory.FinGroupCharZero

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.Sanity

/-- The constant simplicial set on `S` (helper: the discrete simplicial set). -/
abbrev constSSet (S : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj S

lemma constSSet_app {S : Type} {k : ℕ} (f : Δ[k] ⟶ constSSet S) {m : SimplexCategoryᵒᵖ}
    (t : Δ[k].obj m) : f.app m t = yonedaEquiv f := by
  have := yonedaEquiv_symm_app_objEquiv_symm (X := constSSet S) (yonedaEquiv f)
    (stdSimplex.objEquiv t)
  simpa using this

lemma constSSet_comp {S : Type} {k m : ℕ} (a : Δ[m] ⟶ Δ[k]) (f : Δ[k] ⟶ constSSet S) :
    yonedaEquiv (a ≫ f) = yonedaEquiv f := by
  rw [yonedaEquiv_comp]
  exact constSSet_app f _

lemma constSSet_kanComplex (S : Type) : KanComplex (constSSet S) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have key : ∀ j (hj : j ≠ i), yonedaEquiv (f j hj) = yonedaEquiv (f j₀ hj₀) := by
    cases n with
    | zero =>
      intro j hj
      have h1 := Fin.val_ne_of_ne hj
      have h2 := Fin.val_ne_of_ne hj₀
      have h3 := j.isLt
      have h4 := j₀.isLt
      have h5 := i.isLt
      obtain rfl : j = j₀ := Fin.ext (by omega)
      rfl
    | succ n =>
      have h2 : ∀ j k (hj : j ≠ i) (hk : k ≠ i), j < k →
          yonedaEquiv (f j hj) = yonedaEquiv (f k hk) := fun j k hj hk hjk => by
        have := congrArg yonedaEquiv (hf j k hj hk hjk)
        rwa [constSSet_comp, constSSet_comp] at this
      intro j hj
      rcases lt_trichotomy j j₀ with h | rfl | h
      · exact h2 _ _ _ _ h
      · rfl
      · exact (h2 _ _ _ _ h).symm
  obtain ⟨v, hv⟩ : ∃ v : S, yonedaEquiv (f j₀ hj₀) = v := ⟨_, rfl⟩
  rw [hv] at key
  refine ⟨(yonedaEquiv (X := constSSet S) (n := ⦋n + 1⦌)).symm v,
    fun j hj => yonedaEquiv.injective ?_⟩
  rw [constSSet_comp, Equiv.apply_symm_apply, key]

lemma constSSet_filler_unique (S : Type) (m : ℕ) (i : Fin (m + 2))
    (σ τ : Δ[m + 1] ⟶ constSSet S) (h : Λ[m + 1, i].ι ≫ σ = Λ[m + 1, i].ι ≫ τ) : σ = τ := by
  obtain ⟨j, hj⟩ := exists_ne i
  have e := congrArg (fun g => g.app _ ((horn.ι i j hj).app _ (stdSimplex.obj₀Equiv.symm 0))) h
  have e₁ := constSSet_app σ
    (Λ[m + 1, i].ι.app _ ((horn.ι i j hj).app _ (stdSimplex.obj₀Equiv.symm 0)))
  have e₂ := constSSet_app τ
    (Λ[m + 1, i].ι.app _ ((horn.ι i j hj).app _ (stdSimplex.obj₀Equiv.symm 0)))
  apply yonedaEquiv.injective
  rw [← e₁, ← e₂]
  exact e

/-- Degenerate case: the one-point simplicial set (the nerve of the trivial group) is a
categorical `n`-group for every `n`. -/
theorem isCategoricalGroup_punit (n : ℕ) : IsCategoricalGroup n (constSSet PUnit) where
  kanComplex := constSSet_kanComplex PUnit
  filler_unique m i σ τ _ := constSSet_filler_unique PUnit m i σ τ
  vertex_unique := ⟨inferInstanceAs (Unique PUnit)⟩

/-- Non-instance: the discrete simplicial set on two points is a Kan complex with unique horn
fillers in every dimension, yet it is not a categorical `n`-group for any `n` (two objects). -/
theorem not_isCategoricalGroup_bool :
    KanComplex (constSSet Bool) ∧
      (∀ (m : ℕ) (i : Fin (m + 2)) (σ τ : Δ[m + 1] ⟶ constSSet Bool),
        Λ[m + 1, i].ι ≫ σ = Λ[m + 1, i].ι ≫ τ → σ = τ) ∧
      ∀ n, ¬ IsCategoricalGroup n (constSSet Bool) := by
  refine ⟨constSSet_kanComplex Bool, constSSet_filler_unique Bool, fun n h => ?_⟩
  obtain ⟨u⟩ := h.vertex_unique
  have := (u.uniq true).trans (u.uniq false).symm
  cases this

/-- Below dimension `n`, the truncation identifies nothing: for `m < n`, the quotient map
`groupoidTruncation.π n X` is injective on `m`-simplices. -/
theorem groupoidTruncation_π_app_injective {X : SSet.{0}} {n m : ℕ} (hm : m < n)
    (a b : X _⦋m⦌)
    (hab : (groupoidTruncation.π n X).app _ a = (groupoidTruncation.π n X).app _ b) :
    a = b := by
  have hr := Quot.eqvGen_exact hab
  clear hab
  induction hr with
  | rel x y hxy =>
    obtain ⟨H, h₀, h₁, hH⟩ := hxy
    have hH' := hH m hm (𝟙 _)
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp] at hH'
    apply yonedaEquiv.symm.injective
    rw [← h₀, ← h₁, hH']
    simp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In dimension `n`, two `n`-simplices homotopic relative to the boundary `∂Δ[n]` (isomorphic
`(n-1)`-morphisms of the categorical `n`-group) have the same image under the quotient map
`groupoidTruncation.π n X`. -/
theorem groupoidTruncation_π_app_eq_of_homotopic {X : SSet.{0}} {n : ℕ} (x y : X _⦋n⦌)
    (H : Δ[n] ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = yonedaEquiv.symm x) (h₁ : ι₁ ≫ H = yonedaEquiv.symm y)
    (hrel : ∂Δ[n].ι ▷ Δ[1] ≫ H = fst _ _ ≫ ∂Δ[n].ι ≫ yonedaEquiv.symm x) :
    (groupoidTruncation.π n X).app _ x = (groupoidTruncation.π n X).app _ y := by
  refine Quot.sound ⟨H, h₀, h₁, fun k hk s => ?_⟩
  have hs : Subcomplex.range s ≤ ∂Δ[n] := by
    rw [stdSimplex.le_boundary_iff]
    intro h
    have : IsIso (Subcomplex.range s).ι := by rw [h]; infer_instance
    have : HasDimensionLT Δ[k] n := hasDimensionLT_of_le (X := Δ[k]) (d := k + 1) (n := n)
    exact stdSimplex.not_hasDimensionLT n
      ((hasDimensionLT_iff_of_iso (asIso (Subcomplex.range s).ι) n).mp inferInstance)
  rw [← Subcomplex.lift_ι s hs, comp_whiskerRight_assoc, hrel, whiskerRight_fst_assoc]
  simp only [Category.assoc]

/-- The quotient map of the truncation is levelwise surjective: every simplex of
`groupoidTruncation n X` is the class of a simplex of `X`. -/
theorem groupoidTruncation_π_app_surjective (n : ℕ) (X : SSet.{0}) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective ((groupoidTruncation.π n X).app m) := by
  intro y
  induction y using Quot.ind with
  | mk a => exact ⟨a, rfl⟩

/-- If `f` extends to all of `K`, its obstruction vanishes at every simplex. -/
theorem obstructionVanishes_of_extends {K Y : SSet.{0}} (A : K.Subcomplex) (f : (A : SSet) ⟶ Y)
    (g : K ⟶ Y) (hg : A.ι ≫ g = f) {m : ℕ} (σ : Δ[m] ⟶ K)
    (hσ : Subcomplex.range (∂Δ[m].ι ≫ σ) ≤ A) : ObstructionVanishes A f σ hσ :=
  ⟨σ ≫ g, by rw [obstructionCochain, ← hg, Subcomplex.lift_ι_assoc, Category.assoc]⟩

/-- Degenerate case: into the empty simplicial set, the obstruction at a vertex never vanishes
(the boundary of `Δ[0]` is empty, so the extension problem is the existence of a point). -/
theorem not_obstructionVanishes_empty {K : SSet.{0}} (A : K.Subcomplex)
    (f : (A : SSet) ⟶ constSSet PEmpty) (σ : Δ[0] ⟶ K)
    (hσ : Subcomplex.range (∂Δ[0].ι ≫ σ) ≤ A) : ¬ ObstructionVanishes A f σ hσ := by
  rintro ⟨τ, -⟩
  exact (τ.app _ (yonedaEquiv (𝟙 _))).elim

end SSet.Sanity

namespace groupCohomology.Sanity

section LHS

variable {k G : Type} [CommRing k] [Group G] {N : Subgroup G} [N.Normal] {M : Rep.{0} k G}
  (S : groupCohomology.LyndonHochschildSerre N M)

/-- Convergence: the filtration of `H^n(G, M)` is zero beyond degree `n`. -/
theorem filt_eq_bot {n p : ℕ} (h : n < p) : S.filt n p = ⊥ := by
  have anti : Antitone (S.filt n) := antitone_nat_of_succ_le (S.filt_succ_le n)
  exact le_bot_iff.mp ((anti (Nat.succ_le_of_lt h)).trans (S.filt_top n).le)

/-- Convergence: if `H^{p+q}(G, M) = 0` then `E_∞^{p,q} = 0`. -/
theorem eInfinity_subsingleton {p q : ℕ} [Subsingleton (groupCohomology M (p + q))] :
    Subsingleton ((S.E.page ((p + q + 2 : ℕ) : ℤ)).X (p, q)) :=
  (S.eInfinityIso p q).toLinearEquiv.toEquiv.subsingleton

end LHS

/-- Degenerate case `N = G`: the quotient `G/N` is trivial, so `E₂^{p,q} = 0` for `p ≥ 1`. -/
theorem isZero_E₂_of_top {k G : Type} [CommRing k] [Group G] {M : Rep.{0} k G}
    (S : groupCohomology.LyndonHochschildSerre (⊤ : Subgroup G) M) (p q : ℕ) :
    Limits.IsZero ((S.E.page 2).X (p + 1, q)) :=
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  (isZero_groupCohomology_succ_of_subsingleton (S.fiber q) p).of_iso (S.E₂Iso (p + 1) q)

end groupCohomology.Sanity

noncomputable section

universe u

namespace SSet.Sanity.NerveWitness

section GroupNerve

variable {G : Type u} [Group G]

/-- The potential of a simplex of `BG`, the arrows out of the vertex `0`. -/
def pot {n : ℕ} (x : ComposableArrows (SingleObj G) n) (k : Fin (n + 1)) : G :=
  x.map (homOfLE (Fin.zero_le k))

/-- The arrow `k → l` of a simplex of `BG`, `p_l p_k⁻¹` (for any `k`, `l`). -/
def rel {n : ℕ} (x : ComposableArrows (SingleObj G) n) (k l : Fin (n + 1)) : G :=
  pot x l * (pot x k)⁻¹

theorem map_eq_pot {n : ℕ} (x : ComposableArrows (SingleObj G) n) {k l : Fin (n + 1)}
    (h : k ≤ l) : (x.map (homOfLE h) : G) = pot x l * (pot x k)⁻¹ := by
  have e : x.map (homOfLE (Fin.zero_le l)) =
      x.map (homOfLE (Fin.zero_le k)) ≫ x.map (homOfLE h) := by
    rw [← CategoryTheory.Functor.map_comp]; rfl
  change _ = x.map (homOfLE (Fin.zero_le l)) * _
  rw [e, SingleObj.comp_as_mul, pot, mul_inv_cancel_right]

theorem pot_zero {n : ℕ} (x : ComposableArrows (SingleObj G) n) : pot x 0 = 1 :=
  x.map_id 0

theorem ext_pot {n : ℕ} {x y : ComposableArrows (SingleObj G) n} (h : ∀ k, pot x k = pot y k) :
    x = y :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun k l f => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨⟨hkl⟩⟩ := f
    exact (map_eq_pot x hkl).trans ((congrArg₂ _ (h l) (congrArg _ (h k))).trans
      (map_eq_pot y hkl).symm)

theorem ext_rel {n : ℕ} {x y : ComposableArrows (SingleObj G) n}
    (h : ∀ k l, rel x k l = rel y k l) : x = y :=
  ext_pot fun k => by simpa [rel, pot_zero] using h 0 k

/-- The simplex of `BG` with vertex potentials `a`. -/
def mkPot {n : ℕ} (a : Fin (n + 1) → G) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {k l} _ := (a l * (a k)⁻¹ : G)
  map_id k := mul_inv_cancel (a k)
  map_comp {k l r} _ _ := by
    change a r * (a k)⁻¹ = a r * (a l)⁻¹ * (a l * (a k)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

theorem rel_mkPot {n : ℕ} (a : Fin (n + 1) → G) (k l : Fin (n + 1)) :
    rel (mkPot a) k l = a l * (a k)⁻¹ := by
  change a l * (a 0)⁻¹ * (a k * (a 0)⁻¹)⁻¹ = _
  group

theorem rel_δ {n : ℕ} (x : (nerve (SingleObj G)) _⦋n + 1⦌) (j : Fin (n + 2))
    (k l : Fin (n + 1)) :
    rel ((nerve (SingleObj G)).δ j x) k l = rel x (j.succAbove k) (j.succAbove l) := by
  have hp (m : Fin (n + 1)) : pot ((nerve (SingleObj G)).δ j x) m =
      pot x (j.succAbove m) * (pot x (j.succAbove 0))⁻¹ :=
    map_eq_pot x ((Fin.strictMono_succAbove j).monotone (Fin.zero_le m))
  simp only [rel, hp]
  group

/-- Two faces `j < k` of a horn share the vertices outside `{j, k}`. -/
theorem exists_common {n : ℕ} {j k : Fin (n + 3)} (hjk : j < k) {u' u'' : Fin (n + 2)}
    (h : j.succAbove u' = k.succAbove u'') :
    ∃ a : Fin (n + 1), (k.pred (Fin.ne_zero_of_lt hjk)).succAbove a = u' ∧
      (j.castPred (Fin.ne_last_of_lt hjk)).succAbove a = u'' := by
  have hJK : j.castPred (Fin.ne_last_of_lt hjk) ≤ k.pred (Fin.ne_zero_of_lt hjk) := by
    rw [Fin.le_def]; simp only [Fin.coe_castPred, Fin.val_pred]
    have := Fin.lt_def.mp hjk; omega
  have key (a : Fin (n + 1)) := congrArg (fun f => f.toOrderHom a)
    (SimplexCategory.δ_comp_δ hJK)
  have hne : u' ≠ k.pred (Fin.ne_zero_of_lt hjk) := by
    rintro rfl
    rw [Fin.succAbove_pred_of_lt _ _ hjk] at h
    exact Fin.succAbove_ne k u'' h.symm
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
  refine ⟨a, ha, Fin.succAbove_right_injective (p := k) ?_⟩
  have := key a
  simp only [Fin.succ_pred, Fin.castSucc_castPred] at this
  change k.succAbove ((j.castPred _).succAbove a) = j.succAbove ((k.pred _).succAbove a)
    at this
  rw [this, ha, h]

variable {n : ℕ} {i : Fin (n + 3)} {x : ∀ j : Fin (n + 3), j ≠ i → (nerve (SingleObj G)) _⦋n + 1⦌}

/-- Compatible faces agree on the edges they share. -/
theorem rel_faces_eq
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve (SingleObj G)).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve (SingleObj G)).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    {j k : Fin (n + 3)} (hj : j ≠ i) (hk : k ≠ i) {u' v' u'' v'' : Fin (n + 2)}
    (hu : j.succAbove u' = k.succAbove u'') (hv : j.succAbove v' = k.succAbove v'') :
    rel (x j hj) u' v' = rel (x k hk) u'' v'' := by
  have main : ∀ {j k : Fin (n + 3)} (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k)
      {u' v' u'' v'' : Fin (n + 2)}, j.succAbove u' = k.succAbove u'' →
      j.succAbove v' = k.succAbove v'' → rel (x j hj) u' v' = rel (x k hk) u'' v'' := by
    intro j k hj hk hjk u' v' u'' v'' hu hv
    obtain ⟨a, ha₁, ha₂⟩ := exists_common hjk hu
    obtain ⟨b, hb₁, hb₂⟩ := exists_common hjk hv
    have := congrArg (fun z => rel z a b) (hx j k hj hk hjk)
    simp only [rel_δ, ha₁, ha₂, hb₁, hb₂] at this
    exact this
  rcases lt_trichotomy j k with h | rfl | h
  · exact main hj hk h hu hv
  · rw [Fin.succAbove_right_injective hu, Fin.succAbove_right_injective hv]
  · exact (main hk hj h hu.symm hv.symm).symm

/-- In `Fin (n + 3)` any two elements miss a third. -/
theorem exists_ne_ne (a b : Fin (n + 3)) : ∃ j, j ≠ a ∧ j ≠ b := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

/-- The preimage of `u ≠ j` under `δ_j`. -/
def preIdx {j u : Fin (n + 3)} (h : u ≠ j) : Fin (n + 2) := (Fin.exists_succAbove_eq h).choose

theorem succAbove_pre {j u : Fin (n + 3)} (h : u ≠ j) : j.succAbove (preIdx h) = u :=
  (Fin.exists_succAbove_eq h).choose_spec

/-- A face `j ∉ {i, v}`. -/
def face (i v : Fin (n + 3)) : Fin (n + 3) := (exists_ne_ne i v).choose

theorem face_ne (i v : Fin (n + 3)) : face i v ≠ i ∧ face i v ≠ v :=
  (exists_ne_ne i v).choose_spec

/-- The potential of the filler, `v ↦ g_{i → v}`. -/
def fillPot (x : ∀ j : Fin (n + 3), j ≠ i → (nerve (SingleObj G)) _⦋n + 1⦌)
    (v : Fin (n + 3)) : G :=
  rel (x (face i v) (face_ne i v).1) (preIdx (face_ne i v).1.symm) (preIdx (face_ne i v).2.symm)

theorem horn_fill
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve (SingleObj G)).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve (SingleObj G)).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    (j : Fin (n + 3)) (hj : j ≠ i) :
    (nerve (SingleObj G)).δ j (mkPot (fillPot x)) = x j hj := by
  apply ext_rel
  intro u' v'
  have e (w' : Fin (n + 2)) : fillPot x (j.succAbove w') = rel (x j hj) (preIdx hj.symm) w' :=
    rel_faces_eq hx _ hj ((succAbove_pre _).trans (succAbove_pre hj.symm).symm)
      ((succAbove_pre _).trans rfl)
  refine (rel_δ (n := n + 1) (mkPot (fillPot x)) j u' v').trans ?_
  rw [rel_mkPot, e, e]
  simp only [rel]
  group

/-- `BG = N(SingleObj G)` is a Kan complex for every group `G`. -/
theorem kanComplex_nerve_singleObj (G : Type u) [Group G] : KanComplex (nerve (SingleObj G)) := by
  rw [KanComplex.iff]
  intro n i f hf
  rcases n with _ | n
  · refine ⟨yonedaEquiv.symm (mkPot fun _ => (1 : G)), fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    apply ext_pot
    intro k
    have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hk
    exact (pot_zero _).trans (pot_zero _).symm
  · refine ⟨yonedaEquiv.symm (mkPot (fillPot (i := i) fun j hj => yonedaEquiv (f j hj))),
      fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp]
    erw [Equiv.apply_symm_apply]
    refine horn_fill (fun j k hj hk hjk => ?_) j hj
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg _ (hf j k hj hk hjk)

end GroupNerve

section GroupNerve'

variable {G : Type u} [Group G]

/-- A simplex of `BG` of dimension `≥ 2` is determined by its faces `δ_j`, `j ≠ i`. -/
theorem eq_of_δ_eq {n : ℕ} (i : Fin (n + 3)) (x y : (nerve (SingleObj G)) _⦋n + 2⦌)
    (h : ∀ j, j ≠ i → (nerve (SingleObj G)).δ j x = (nerve (SingleObj G)).δ j y) : x = y := by
  have key (z : (nerve (SingleObj G)) _⦋n + 2⦌) (v : Fin (n + 3)) : rel z i v =
      rel ((nerve (SingleObj G)).δ (face i v) z) (preIdx (face_ne i v).1.symm)
        (preIdx (face_ne i v).2.symm) := by
    rw [rel_δ, succAbove_pre, succAbove_pre]
  have e (z : (nerve (SingleObj G)) _⦋n + 2⦌) (k l : Fin (n + 3)) :
      rel z k l = rel z i l * (rel z i k)⁻¹ := by
    simp only [rel]
    group
  apply ext_rel
  intro k l
  rw [e x, e y, key x l, key y l, key x k, key y k, h _ (face_ne i l).1, h _ (face_ne i k).1]

/-- `BG` has a single vertex. -/
abbrev uniqueVertex : Unique ((nerve (SingleObj G)) _⦋0⦌) where
  default := mkPot fun _ => (1 : G)
  uniq x := ext_pot fun k => by
    have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hk
    exact (pot_zero _).trans (pot_zero _).symm

end GroupNerve'

/-- The cyclic group `C₂` of order two. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

end SSet.Sanity.NerveWitness

namespace SSet.Sanity

/-- The nerve `BG = N(SingleObj G)` of a group is a categorical `0`-group (helper for the
witness below). -/
theorem isCategoricalGroup_nerve_prepWitness (G : Type u) [Group G] :
    IsCategoricalGroup 0 (nerve (SingleObj G)) where
  kanComplex := NerveWitness.kanComplex_nerve_singleObj G
  filler_unique m i σ τ hm h := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    apply yonedaEquiv.injective
    refine NerveWitness.eq_of_δ_eq i _ _ fun j hj => ?_
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    have := congrArg (horn.ι i j hj ≫ ·) h
    simpa using this
  vertex_unique := ⟨NerveWitness.uniqueVertex⟩

/-- Example: `BC₂`, the nerve of the cyclic group of order two, is a categorical `0`-group (the
delooping of `C₂`; cf. Etingof–Nikshych–Ostrik §2.2).
Non-degenerate: its vertex is unique, but it has two edges (the group is non-trivial).
Catalogue: rt-def-categorical-n-group. -/
theorem isCategoricalGroup_nerve_C₂_prepWitness :
    IsCategoricalGroup 0 (nerve (SingleObj NerveWitness.C₂)) :=
  isCategoricalGroup_nerve_prepWitness NerveWitness.C₂

end SSet.Sanity

namespace SSet.Sanity.RealisationPlumbing

/-- A morphism from a simplicial set with at most one vertex to a constant simplicial set
factors through any endomorphism passing through the point `Δ[0]`. -/
theorem eq_comp_of_subsingleton_vertex {X : SSet.{0}} {S : Type} [Subsingleton (X _⦋0⦌)]
    (p : X ⟶ Δ[0]) (v : Δ[0] ⟶ X) (k : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) :
    k = p ≫ v ≫ k := by
  have key (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
      k.app m x = k.app _ (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x) := by
    have h := ConcreteCategory.congr_hom (k.naturality (SimplexCategory.const ⦋0⦌ m.unop 0).op) x
    exact h.symm
  ext m x
  exact (key m x).trans ((congrArg _ (Subsingleton.elim _ _)).trans (key m _).symm)

end SSet.Sanity.RealisationPlumbing

namespace SSet.Sanity

/-- Agreement of Mathlib's geometric realisation `SSet.toTop` with the source's classifying
space: for a categorical `n`-group presented by its delooping `X`, the space
`BG = SSet.toTop.obj X` is connected. Every continuous map `BG → Bool` is adjoint to a map from
`X` to the constant simplicial set on `Bool`, which is constant because `X` has a single vertex.
Catalogue: rt-con-classifying-space-n-groupoid-nerve-higher-groupoid. -/
theorem connectedSpace_toTop_obj_of_isCategoricalGroup {n : ℕ} {X : SSet.{0}}
    (hX : IsCategoricalGroup n X) : ConnectedSpace (SSet.toTop.obj X) := by
  obtain ⟨u⟩ := hX.vertex_unique
  let v : Δ[0] ⟶ X := yonedaEquiv.symm u.default
  let p : X ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hconst : ∀ f : SSet.toTop.obj X → Bool, Continuous f → ∀ x y, f x = f y := by
    intro f hf x y
    let T : TopCat.{0} := TopCat.of Bool
    let F : SSet.toTop.obj X ⟶ T := TopCat.ofHom ⟨f, hf⟩
    have hF : F = SSet.toTop.map (p ≫ v) ≫ F := by
      apply (sSetTopAdj.homEquiv X T).injective
      rw [sSetTopAdj.homEquiv_naturality_left,
        ← cancel_mono (TopCat.toSSetIsoConst T).hom, Category.assoc, Category.assoc]
      exact RealisationPlumbing.eq_comp_of_subsingleton_vertex p v _
    have hF' : F = SSet.toTop.map p ≫ SSet.toTop.map v ≫ F := by
      rw [← Category.assoc, ← Functor.map_comp]
      exact hF
    change F x = F y
    calc F x = F (SSet.toTop.map v (SSet.toTop.map p x)) := ConcreteCategory.congr_hom hF' x
      _ = F (SSet.toTop.map v (SSet.toTop.map p y)) := by
        rw [Subsingleton.elim (SSet.toTop.map p x) (SSet.toTop.map p y)]
      _ = F y := (ConcreteCategory.congr_hom hF' y).symm
  exact @ConnectedSpace.mk _ _ (preconnectedSpace_of_forall_constant hconst)
    ⟨SSet.toTop.map v default⟩

end SSet.Sanity

namespace groupCohomology.Sanity.LHSWitness

open Limits

section LHS

variable {k : Type} [Field k] [CharZero k]

/-- Over a field of characteristic zero, positive-degree cohomology of a finite group
vanishes (every representation is projective, Maschke). -/
theorem isZero_groupCohomology_succ {H : Type} [Group H] [Finite H] (A : Rep.{0} k H) (n : ℕ) :
    IsZero (groupCohomology A (n + 1)) := by
  have : NeZero (Nat.card H : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact (isZero_Ext_succ_of_projective (Rep.trivial k H k) A n).of_iso
    (groupCohomologyIsoExt _ _)

theorem subsingleton_groupCohomology {H : Type} [Group H] [Finite H] (A : Rep.{0} k H) {n : ℕ}
    (hn : n ≠ 0) : Subsingleton (groupCohomology A n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ A m)

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (M : Rep.{0} k G)

/-- The fibre `H^q(N, M)` as a `G/N`-representation: `M^N` for `q = 0`, zero above. -/
def lhsFiber : ℕ → Rep.{0} k (G ⧸ N)
| 0 => M.quotientToInvariants N
| _ + 1 => Rep.trivial k (G ⧸ N) PUnit.{1}

/-- `lhsFiber N M q ≅ H^q(N, M)`. -/
def lhsFiberIso : (q : ℕ) →
    (ModuleCat.of k (lhsFiber N M q).V ≅ groupCohomology (Rep.res N.subtype M) q)
| 0 => (groupCohomology.H0Iso (Rep.res N.subtype M)).symm
| q + 1 => IsZero.iso (ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit.{1}))
      (isZero_groupCohomology_succ _ q)

/-- The `r`-th page, `E_r^{p,q} = H^p(G/N, H^q(N, M))` with zero differentials. -/
def lhsPage (r : ℤ) :
    HomologicalComplex (ModuleCat.{0} k) (ComplexShape.spectralSequenceNat ⟨r, 1 - r⟩) where
  X pq := groupCohomology (lhsFiber N M pq.2) pq.1
  d _ _ := 0

/-- The spectral sequence with pages `lhsPage` (all differentials vanish). -/
def lhsSpectralSequence : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} k) where
  page r _ := lhsPage N M r
  iso r _ pq _ _ := ((lhsPage N M r).isoHomologyπ _ pq rfl rfl).symm ≪≫
    (lhsPage N M r).iCyclesIso pq _ rfl rfl

/-- The filtration `F^0 H^n = H^n`, `F^{p+1} H^n = 0`. -/
def lhsFilt (n : ℕ) : ℕ → Submodule k (groupCohomology M n)
| 0 => ⊤
| _ + 1 => ⊥

/-- Inflation `H⁰(G/N, M^N) ⟶ H⁰(G, M)`. -/
abbrev lhsInf0 : groupCohomology (M.quotientToInvariants N) 0 ⟶ groupCohomology M 0 :=
  (groupCohomology.infNatTrans k N 0).app M

omit [CharZero k] [Finite G] in
theorem lhsInf0_apply (x : groupCohomology (M.quotientToInvariants N) 0) :
    ((groupCohomology.H0Iso M).hom ((lhsInf0 N M).hom x)).val =
      ((groupCohomology.H0Iso (M.quotientToInvariants N)).hom x).val.val := by
  have := groupCohomology.map_H0Iso_hom_f_apply (QuotientGroup.mk' N)
    (Rep.ofHom (M.ρ.quotientToInvariants_lift N)) x
  exact this

omit [CharZero k] [Finite G] in
theorem lhsInf0_bijective : Function.Bijective (lhsInf0 N M).hom := by
  have hA : Function.Injective (groupCohomology.H0Iso (M.quotientToInvariants N)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hM : Function.Injective (groupCohomology.H0Iso M).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine ⟨fun x y hxy => hA (Subtype.ext (Subtype.ext ?_)), fun y => ?_⟩
  · rw [← lhsInf0_apply, ← lhsInf0_apply, hxy]
  · let v := (groupCohomology.H0Iso M).hom y
    let w : (M.ρ.quotientToInvariants N).invariants := ⟨⟨v.1, fun n => v.2 n⟩, fun gN => by
      induction gN using QuotientGroup.induction_on with
      | H g => exact Subtype.ext (v.2 g)⟩
    refine ⟨(groupCohomology.H0Iso (M.quotientToInvariants N)).inv w, hM (Subtype.ext ?_)⟩
    rw [lhsInf0_apply]
    erw [Iso.inv_hom_id_apply]

/-- `H⁰(G, M) ≅ F⁰ H⁰ / F¹ H⁰`. -/
def lhsQuot0 : groupCohomology M 0 ≃ₗ[k]
    (lhsFilt M 0 0 ⧸ (lhsFilt M 0 1).comap (lhsFilt M 0 0).subtype) :=
  (Submodule.topEquiv (M := groupCohomology M 0)).symm ≪≫ₗ
    (Submodule.quotEquivOfEqBot _ (Submodule.comap_bot _ |>.trans
      (Submodule.ker_subtype _))).symm

/-- `E_∞^{p,q} ≅ F^p H^{p+q} / F^{p+1} H^{p+q}`. -/
def lhsEInfinityIso :
    (p q : ℕ) → ((lhsSpectralSequence N M).page ((p + q + 2 : ℕ) : ℤ)).X (p, q) ≅
      ModuleCat.of k (lhsFilt M (p + q) p ⧸ (lhsFilt M (p + q) (p + 1)).comap
        (lhsFilt M (p + q) p).subtype)
| 0, 0 => (LinearEquiv.ofBijective _ (lhsInf0_bijective N M)).toModuleIso ≪≫
      (lhsQuot0 M).toModuleIso
| p + 1, q => IsZero.iso (isZero_groupCohomology_succ _ p) <| by
      have := subsingleton_groupCohomology M (n := p + 1 + q) (by omega)
      exact ModuleCat.isZero_of_subsingleton _
| 0, q + 1 => by
      refine IsZero.iso (?_ : IsZero (groupCohomology (lhsFiber N M (q + 1)) 0)) ?_
      · have : Subsingleton ((lhsFiber N M (q + 1)).ρ.invariants) :=
          ⟨fun a b => Subtype.ext (Subsingleton.elim (α := PUnit.{1}) _ _)⟩
        exact (ModuleCat.isZero_of_subsingleton
          (ModuleCat.of k ((lhsFiber N M (q + 1)).ρ.invariants))).of_iso
          (groupCohomology.H0Iso _)
      · have := subsingleton_groupCohomology M (n := 0 + (q + 1)) (by omega)
        exact ModuleCat.isZero_of_subsingleton _

end LHS

/-- The cyclic group `C₂` of order two. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

end groupCohomology.Sanity.LHSWitness

namespace groupCohomology.Sanity.LHSWitness

variable {k : Type} [Field k] [CharZero k]
variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (M : Rep.{0} k G)

/-- The Lyndon–Hochschild–Serre spectral sequence of `1 → N → G → G/N → 1` for a finite group
`G` over a field of characteristic zero, with coefficients in any `M`: it collapses to
`E₂^{0,0} = (M^N)^{G/N}` (helper for the witness below). -/
def lhsOfCharZero : groupCohomology.LyndonHochschildSerre N M where
  E := lhsSpectralSequence N M
  fiber := lhsFiber N M
  fiberIso := lhsFiberIso N M
  fiber_ρ q g := by
    cases q with
    | zero =>
      ext x
      have hinj : Function.Injective (groupCohomology.H0Iso (Rep.res N.subtype M)).hom :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      apply hinj
      apply Subtype.ext
      have := groupCohomology.map_H0Iso_hom_f_apply (MulAut.conjNormal (H := N) g⁻¹).toMonoidHom
        (Rep.resConj N M g⁻¹) ((groupCohomology.H0Iso (Rep.res N.subtype M)).inv x)
      refine Eq.trans ?_ this.symm
      simp only [lhsFiberIso, Iso.symm_hom]
      erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
      show M.ρ g x.1 = M.ρ g⁻¹⁻¹ x.1
      rw [inv_inv]
    | succ q => exact (isZero_groupCohomology_succ _ q).eq_of_tgt _ _
  E₂Iso _ _ := Iso.refl _
  filt := lhsFilt M
  filt_succ_le _ _ := bot_le
  filt_zero _ := rfl
  filt_top _ := rfl
  eInfinityIso := lhsEInfinityIso N M
  edgeBottom_eq_inf p φ hφ := by
    cases p with
    | succ p => exact (isZero_groupCohomology_succ _ p).eq_of_src _ _
    | zero =>
      have h := congrArg ModuleCat.Hom.hom hφ
      have hmap : groupCohomology.map (MonoidHom.id (G ⧸ N)) (A := lhsFiber N M 0)
          (B := M.quotientToInvariants N) φ 0 = 𝟙 _ := by
        rw [← groupCohomology.map_id]
        exact groupCohomology.map_congr rfl (h.trans (by erw [Iso.inv_hom_id]; rfl)) 0
      rw [hmap]
      ext x
      rfl

end groupCohomology.Sanity.LHSWitness

namespace groupCohomology.Sanity

/-- Witness: the Lyndon–Hochschild–Serre spectral sequence of `1 → C₂ × 1 → C₂ × C₂ → C₂ → 1`
(`N` the kernel of the second projection) with coefficients in the regular representation
`ℚ[C₂ × C₂]`. It collapses to `E₂^{0,0} = (ℚ[C₂ × C₂]^{C₂ × 1})^{C₂} = ℚ[C₂ × C₂]^{C₂ × C₂}`, the
edge map being inflation (ENO, *Fusion categories and homotopy theory*, Equation (80)).
Catalogue: rt-con-lyndon-hochschild-serre-spectral-sequence. -/
def lhs_C₂C₂_prepWitness :
    groupCohomology.LyndonHochschildSerre
      (MonoidHom.ker (MonoidHom.snd LHSWitness.C₂ LHSWitness.C₂))
      (Rep.leftRegular ℚ (LHSWitness.C₂ × LHSWitness.C₂)) :=
  LHSWitness.lhsOfCharZero _ _

end groupCohomology.Sanity

end

