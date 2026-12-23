import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Relative products in nerves of categories

Let `P : D ⥤ E` be a functor.  Morphisms `f i : x ⟶ c i` exhibit `x` as a product of the `c i`
relative to the map of nerves of `P` if a family of morphisms into the `c i` over a morphism into
`P x` is the same as a morphism into `x` over it.  The proof works for all strict Segal simplicial
sets: a simplex there is given by its last face and its last edge, and the fillers that the notion
of a relative product asks for are found and compared on edges.

## Main results

* `ComplementaryLemmas.NerveOperads.isDiscreteRelativeLimit`: the criterion for strict Segal sets.
* `ComplementaryLemmas.NerveOperads.isDiscreteRelativeLimit_nerveMap`: the criterion for nerves.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace ComplementaryLemmas.NerveOperads

section Segal

variable {X : SSet.{u}} {m : ℕ} [X.IsStrictSegal]

/-- Simplices with the same edges between neighbouring vertices are equal. -/
theorem ext_arrow {s t : X _⦋m + 1⦌} (h : ∀ i : Fin (m + 1),
    X.map (SimplexCategory.mkOfSucc i).op s = X.map (SimplexCategory.mkOfSucc i).op t) : s = t :=
  (StrictSegal.ofIsStrictSegal X).spineInjective (Path.ext' fun i => by
    change (X.spine _ s).arrow i = (X.spine _ t).arrow i
    rw [spine_arrow, spine_arrow, h])

/-- A simplex is determined by its last face and its last edge. -/
theorem ext_last {s t : X _⦋m + 1⦌} (h : X.δ (Fin.last (m + 1)) s = X.δ (Fin.last (m + 1)) t)
    (h' : X.map (SimplexCategory.mkOfSucc (Fin.last m)).op s =
      X.map (SimplexCategory.mkOfSucc (Fin.last m)).op t) : s = t :=
  ext_arrow fun i => by
    induction i using Fin.lastCases with
    | last => exact h'
    | cast i =>
      have e := congrArg (X.map (SimplexCategory.mkOfSucc i).op) h
      rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
        SimplexCategory.mkOfSucc_δ_lt (by simp [Fin.lt_def])] at e
      exact e

/-- An edge out of the last vertex of a simplex extends the simplex. -/
theorem exists_snoc (s : X _⦋m⦌) (e : X _⦋1⦌)
    (he : X.δ 1 e = X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op s) :
    ∃ t : X _⦋m + 1⦌, X.δ (Fin.last (m + 1)) t = s ∧
      X.map (SimplexCategory.mkOfSucc (Fin.last m)).op t = e := by
  let F := X.spine m s
  let f : Path X (m + 1) := {
    vertex := Fin.snoc (α := fun _ => X _⦋0⦌) F.vertex (X.δ 0 e)
    arrow := Fin.snoc (α := fun _ => X _⦋1⦌) F.arrow e
    arrow_src i := by
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact he
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact F.arrow_src i
    arrow_tgt i := by
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
        rfl
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact F.arrow_tgt i }
  have hs (i : Fin (m + 1)) : X.map (SimplexCategory.mkOfSucc i).op
      ((StrictSegal.ofIsStrictSegal X).spineToSimplex f) =
        Fin.snoc (α := fun _ => X _⦋1⦌) F.arrow e i := by
    rw [StrictSegal.spineToSimplex_arrow]
  refine ⟨(StrictSegal.ofIsStrictSegal X).spineToSimplex f, ?_, (hs _).trans (Fin.snoc_last _ _)⟩
  cases m with
  | zero =>
    have h := (hs 0).trans (Fin.snoc_last (α := fun _ => X _⦋1⦌) _ _)
    rw [SimplexCategory.mkOfSucc_eq_id, op_id, Functor.map_id_apply] at h
    rw [h]
    refine he.trans ?_
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  | succ m =>
    refine ext_arrow fun i => ?_
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.mkOfSucc_δ_lt (Fin.castSucc_lt_last i.succ), hs, Fin.snoc_castSucc]
    exact spine_arrow _ _ s i

/-- Maps into a strict Segal set that agree on edges are equal. -/
theorem hom_ext_edges {Z : SSet.{u}} {a b : Z ⟶ X} (h : ∀ z : Z _⦋1⦌, a.app _ z = b.app _ z) :
    a = b := by
  have h₀ : ∀ z : Z _⦋0⦌, a.app _ z = b.app _ z := fun z => by
    have hz : Z.δ 1 (Z.σ 0 z) = z := SSet.δ_comp_σ_succ_apply (i := 0) z
    rw [← hz, SSet.δ_naturality_apply, SSet.δ_naturality_apply, h]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨⟨d⟩⟩ := d
  cases d with
  | zero => exact h₀ z
  | succ d =>
    refine ext_arrow fun i => ?_
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact h _

end Segal

section Values

variable {X : SSet.{u}} {m : ℕ} {L : (Δ[m] : SSet.{u}).Subcomplex}

/-- The value of a map out of a simplicial subset of a simplex. -/
def val (a : (L : SSet.{u}) ⟶ X) {j : ℕ} (θ : ⦋j⦌ ⟶ ⦋m⦌)
    (h : stdSimplex.objEquiv.symm θ ∈ L.obj (op ⦋j⦌)) : X _⦋j⦌ :=
  a.app _ ⟨_, h⟩

/-- The faces of a value are values. -/
theorem map_val (a : (L : SSet.{u}) ⟶ X) {j l : ℕ} (ψ : ⦋l⦌ ⟶ ⦋j⦌) {θ : ⦋j⦌ ⟶ ⦋m⦌}
    (h : stdSimplex.objEquiv.symm θ ∈ L.obj (op ⦋j⦌)) {η : ⦋l⦌ ⟶ ⦋m⦌} (hη : ψ ≫ θ = η) :
    X.map ψ.op (val a θ h) = val a η (hη ▸ L.map ψ.op h) := by
  subst hη
  exact (NatTrans.naturality_apply a ψ.op _).symm

end Values

section Product

/-- Two restrictions of a simplex in one. -/
theorem map_map (X : SSet.{u}) {a b c : SimplexCategory} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    (e : f ≫ g = h) (s : X.obj (op c)) : X.map f.op (X.map g.op s) = X.map h.op s := by
  rw [← Functor.map_comp_apply, ← op_comp, e]

variable {X Y : SSet.{u}} [X.IsStrictSegal] [Y.IsStrictSegal] {p : X ⟶ Y}

/-- A simplex that misses a vertex lies in the boundary. -/
theorem mem_boundary {k j : ℕ} {θ : ⦋j⦌ ⟶ ⦋k + 1⦌} (c : Fin (k + 2))
    (hc : ∀ l, θ.toOrderHom l ≠ c) :
    stdSimplex.objEquiv.symm θ ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋j⦌) :=
  (mem_boundary_iff_notMem_range _).2 ⟨c, fun ⟨l, hl⟩ => hc l hl⟩

/-- A simplex that misses a vertex other than the last one lies in the horn at the last vertex. -/
theorem mem_horn {k j : ℕ} {θ : ⦋j⦌ ⟶ ⦋k + 2⦌} (c : Fin (k + 2))
    (hc : ∀ l, θ.toOrderHom l ≠ c.castSucc) : stdSimplex.objEquiv.symm θ ∈
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj (op ⦋j⦌) :=
  (mem_horn_iff_notMem_range _ _).2 ⟨c.castSucc, Fin.castSucc_ne_last _, fun ⟨l, hl⟩ => hc l hl⟩

/-- Products relative to a map of strict Segal sets can be recognised on edges: edges `g i` out of a
vertex `y` to the targets of the `f i`, with triangles on an edge `w` downstairs, come from exactly
one edge from `y` to `x` over `w`. -/
theorem isDiscreteRelativeLimit {x : X _⦋0⦌} {n : ℕ} {f : Fin n → X _⦋1⦌}
    (hf : ∀ i, X.δ 1 (f i) = x)
    (H : ∀ (y : X _⦋0⦌) (w : Y _⦋1⦌) (g : Fin n → X _⦋1⦌) (t : Fin n → Y _⦋2⦌),
      Y.δ 1 w = p.app _ y → Y.δ 0 w = p.app _ x → (∀ i, X.δ 1 (g i) = y ∧
        X.δ 0 (g i) = X.δ 0 (f i) ∧ Y.δ 2 (t i) = w ∧ Y.δ 0 (t i) = p.app _ (f i) ∧
          Y.δ 1 (t i) = p.app _ (g i)) →
      ∃! h : X _⦋1⦌, (X.δ 1 h = y ∧ X.δ 0 h = x ∧ p.app _ h = w) ∧ ∀ i, ∃ s : X _⦋2⦌,
        X.δ 2 s = h ∧ X.δ 0 s = f i ∧ X.δ 1 s = g i) :
    IsDiscreteRelativeLimit p x f := by
  intro k ω₀ σ τ₀ τ h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨t₀, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ₀
  obtain ⟨t, rfl⟩ : ∃ t : Fin n → Y _⦋k + 2⦌, τ = fun i => SSet.yonedaEquiv.symm (t i) :=
    ⟨fun i => SSet.yonedaEquiv (τ i), funext fun i => (Equiv.symm_apply_apply _ _).symm⟩
  have h₆' (i) : Y.δ (Fin.last (k + 2)) (t i) = t₀ := SSet.yonedaEquiv.symm.injective
    ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm.trans (h₆ i))
  have h₄' {j : ℕ} (θ : ⦋j⦌ ⟶ ⦋k + 1⦌) (h) : p.app _ (val ω₀ θ h) = Y.map θ.op t₀ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₄ _) ⟨_, h⟩).symm.trans
      (yonedaEquiv_symm_app_objEquiv_symm t₀ θ)
  have h₅' (i) {j : ℕ} (θ : ⦋j⦌ ⟶ ⦋k + 2⦌) (h) : p.app _ (val (σ i) θ h) = Y.map θ.op (t i) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h₅ i) _) ⟨_, h⟩).symm.trans
      (yonedaEquiv_symm_app_objEquiv_symm (t i) θ)
  have h₃' (i) {j : ℕ} (θ : ⦋j⦌ ⟶ ⦋k + 1⦌) (h h') :
      val (σ i) (θ ≫ SimplexCategory.δ (Fin.last (k + 2))) h' = val ω₀ θ h :=
    h₃ i _ ⟨_, h⟩ ⟨_, h'⟩ rfl
  have hδ (l : Fin (k + 1)) :
      (SimplexCategory.δ (n := k) (Fin.last (k + 1))).toOrderHom l = l.castSucc :=
    Fin.succAbove_last_apply l
  have hδ' (l : Fin (k + 2)) :
      (SimplexCategory.δ (n := k + 1) (Fin.last (k + 2))).toOrderHom l = l.castSucc :=
    Fin.succAbove_last_apply l
  have hF₀ : stdSimplex.objEquiv.symm (SimplexCategory.δ (Fin.last (k + 1))) ∈
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋k⦌) :=
    mem_boundary (Fin.last _) fun l => (hδ l).trans_ne (Fin.castSucc_ne_last l)
  let F : X _⦋k⦌ := val ω₀ _ hF₀
  have hF (θ : ⦋1⦌ ⟶ ⦋k⦌) : stdSimplex.objEquiv.symm (θ ≫ SimplexCategory.δ (Fin.last (k + 1))) ∈
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) :=
    mem_boundary (Fin.last _) fun l =>
      (hδ (θ.toOrderHom l)).trans_ne (Fin.castSucc_ne_last (θ.toOrderHom l))
  let K : Fin (k + 2) := (Fin.last k).castSucc
  have he (a : Fin (k + 2)) : stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a.castSucc
      (Fin.last _) (Fin.le_last _)) ∈
        (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
    obtain ⟨c, hc⟩ := exists_ne a
    exact mem_horn c (Fin.forall_fin_two.2 ⟨fun h => hc (Fin.castSucc_injective _ h).symm,
      (Fin.castSucc_ne_last c).symm⟩)
  let e (i) (a : Fin (k + 2)) : X _⦋1⦌ := val (σ i) _ (he a)
  have h₂' (i) : e i (Fin.last _) = f i := by
    refine Eq.trans ?_ (h₂ i)
    refine congrArg ((σ i).app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => ?_))
    fin_cases l <;> rfl
  have hv (a : Fin (k + 2)) : stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ a) ∈
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    obtain ⟨c, hc⟩ := exists_ne a
    exact mem_boundary c fun _ h => hc h.symm
  have hw : stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ (Fin.last _)) ∈
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
    mem_horn 0 fun _ => (Fin.castSucc_ne_last _).symm
  have hx : val ω₀ _ (hv (Fin.last _)) = x := h₁ ⟨_, _⟩ rfl
  let l (a : Fin (k + 2)) : ⦋1⦌ ⟶ ⦋k + 1⦌ := SimplexCategory.mkOfLe a (Fin.last _) (Fin.le_last a)
  let T (a : Fin (k + 2)) : ⦋2⦌ ⟶ ⦋k + 2⦌ := SimplexCategory.mkOfLeComp a.castSucc
    (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
    (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a)) (Fin.le_last _)
  have hT (a) : SimplexCategory.δ 2 ≫ T a = l a ≫ SimplexCategory.δ (Fin.last (k + 2)) :=
    SimplexCategory.Hom.ext_one_left _ _ (hδ' a).symm (hδ' (Fin.last _)).symm
  have key (a : Fin (k + 2)) := H (val ω₀ _ (hv a)) (Y.map (l a).op t₀) (fun i => e i a)
    (fun i => Y.map (T a).op (t i))
    (by
      rw [h₄']
      exact map_map Y (SimplexCategory.Hom.ext_zero_left _ _) _)
    (by
      rw [← hx, h₄']
      exact map_map Y (SimplexCategory.Hom.ext_zero_left _ _) _)
    (fun i => ⟨by
      refine (map_val (σ i) _ _ (η := SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ a ≫
        SimplexCategory.δ (Fin.last _)) ?_).trans (h₃' i _ (hv a) _)
      exact SimplexCategory.Hom.ext_zero_left _ _ (hδ' a).symm, by
      rw [← h₂' i]
      exact (map_val (σ i) _ _ (SimplexCategory.Hom.ext_zero_left _ _)).trans
        (map_val (σ i) _ _ rfl).symm, by
      refine (map_map Y (hT a) _).trans ?_
      rw [← h₆' i]
      exact (map_map Y rfl _).symm, by
      rw [← h₂' i, h₅']
      exact map_map Y (SimplexCategory.Hom.ext_one_left _ _) _, by
      rw [h₅']
      exact map_map Y (SimplexCategory.Hom.ext_one_left _ _) _⟩)
  obtain ⟨h, ⟨⟨hh₁, hh₀, hhp⟩, htri⟩, -⟩ := key K
  obtain ⟨ω, hω, hω'⟩ := exists_snoc F h (hh₁.trans
    (map_val ω₀ _ _ (SimplexCategory.Hom.ext_zero_left _ _ (hδ _))).symm)
  have hωx : X.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op ω = x := by
    rw [← hh₀, ← hω']
    exact (map_map X (SimplexCategory.Hom.ext_zero_left _ _) _).symm
  choose S hS hS' using fun i => exists_snoc ω (f i) ((hf i).trans hωx.symm)
  have hωp : p.app _ ω = t₀ := by
    refine ext_last ?_ ?_
    · rw [← SSet.δ_naturality_apply, hω, h₄']
      rfl
    · rw [← NatTrans.naturality_apply, hω', hhp]
      rfl
  have hSp (i) : p.app _ (S i) = t i := by
    refine ext_last ?_ ?_
    · rw [← SSet.δ_naturality_apply, hS, hωp, h₆']
    · rw [← NatTrans.naturality_apply, hS', ← h₂' i, h₅']
      rfl
  have hSK (i) : X.map (SimplexCategory.δ 1 ≫ T K).op (S i) = e i K := by
    obtain ⟨s, hs₂, hs₀, hs₁⟩ := htri i
    rw [← hs₁, ← map_map X rfl]
    refine congrArg (X.δ 1) (ext_last ((map_map X (hT K) _).trans ?_) ?_)
    · exact (map_map X rfl _).symm.trans ((congrArg (X.map (l K).op) (hS i)).trans
        (hω'.trans hs₂.symm))
    · refine (map_map X (SimplexCategory.Hom.ext_one_left _ _) _).trans ((hS' i).trans ?_)
      rw [← hs₀, show SimplexCategory.mkOfSucc (Fin.last 1) = SimplexCategory.δ 0 from
        SimplexCategory.mkOfSucc_one_eq_δ]
      rfl
  have hSe (i) (a) : X.map (SimplexCategory.δ 1 ≫ T a).op (S i) = e i a := by
    induction a using Fin.lastCases with
    | last =>
      rw [h₂' i, ← hS' i]
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋k + 2⦌ => X.map θ.op (S i))
        (SimplexCategory.Hom.ext_one_left _ _)
    | cast a =>
      let θ : ⦋1⦌ ⟶ ⦋k⦌ := SimplexCategory.mkOfLe a (Fin.last k) (Fin.le_last a)
      let U : ⦋2⦌ ⟶ ⦋k + 2⦌ := SimplexCategory.mkOfLeComp a.castSucc.castSucc K.castSucc
        (Fin.last (k + 2)) (Fin.castSucc_le_castSucc_iff.2
          (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))) (Fin.le_last _)
      have hU : SimplexCategory.δ 2 ≫ U =
          (θ ≫ SimplexCategory.δ (Fin.last (k + 1))) ≫ SimplexCategory.δ (Fin.last (k + 2)) :=
        SimplexCategory.Hom.ext_one_left _ _
          ((congrArg _ (hδ a)).trans (hδ' a.castSucc)).symm
          ((congrArg _ (hδ (Fin.last k))).trans (hδ' K)).symm
      have hmem : stdSimplex.objEquiv.symm U ∈
          (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) := by
        refine mem_horn (Fin.last _) fun l => ?_
        fin_cases l
        exacts [fun h => Fin.castSucc_ne_last a (Fin.castSucc_injective _ h),
          fun h => Fin.castSucc_ne_last (Fin.last k) (Fin.castSucc_injective _ h),
          (Fin.castSucc_ne_last _).symm]
      have hs : X.map U.op (S i) = val (σ i) U hmem := by
        refine ext_last ((map_map X hU _).trans ?_) ?_
        · refine Eq.trans ?_ ((map_val _ _ _ hU).trans
            ((h₃' i _ (hF θ) _).trans (map_val ω₀ θ hF₀ rfl).symm)).symm
          exact (map_map X rfl _).symm.trans ((congrArg (X.map (θ ≫ SimplexCategory.δ _).op)
            (hS i)).trans ((map_map X rfl _).symm.trans (congrArg (X.map θ.op) hω)))
        · exact (map_map X (SimplexCategory.Hom.ext_one_left _ _) _).trans ((hSK i).trans
            (map_val _ _ _ (SimplexCategory.Hom.ext_one_left _ _)).symm)
      refine (map_map X (SimplexCategory.Hom.ext_one_left _ _) _).symm.trans
        ((congrArg (X.δ 1) hs).trans (map_val _ _ _ (SimplexCategory.Hom.ext_one_left _ _)))
  have hωv (a) : X.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ a).op ω = val ω₀ _ (hv a) := by
    induction a using Fin.lastCases with
    | last => exact hωx.trans hx.symm
    | cast a =>
      have h := SimplexCategory.Hom.ext_zero_left (SimplexCategory.const ⦋0⦌ ⦋k⦌ a ≫
        SimplexCategory.δ (Fin.last (k + 1))) (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ a.castSucc) (hδ a)
      exact (map_map X h _).symm.trans ((congrArg _ hω).trans (map_val _ _ _ h))
  have hωω₀ (θ : ⦋1⦌ ⟶ ⦋k + 1⦌) (hθ) : X.map θ.op ω = val ω₀ θ hθ := by
    obtain ⟨a, b, hab, rfl⟩ : ∃ a b hab, θ = SimplexCategory.mkOfLe a b hab :=
      ⟨θ.toOrderHom 0, θ.toOrderHom 1, θ.toOrderHom.monotone (Fin.zero_le 1),
        SimplexCategory.Hom.ext_one_left _ _⟩
    induction b using Fin.lastCases with
    | last =>
      refine (key a).unique ⟨⟨?_, ?_, ?_⟩, fun i => ⟨X.map (T a).op (S i), ?_, ?_, ?_⟩⟩
        ⟨⟨?_, ?_, ?_⟩, fun i => ⟨val (σ i) (T a) ?_, ?_, ?_, ?_⟩⟩
      · rw [← hωv]
        exact map_map X (SimplexCategory.Hom.ext_zero_left _ _) _
      · rw [← hωx]
        exact map_map X (SimplexCategory.Hom.ext_zero_left _ _) _
      · rw [NatTrans.naturality_apply, hωp]
      · rw [← hS i]
        exact (map_map X (hT a) _).trans (map_map X rfl _).symm
      · rw [← hS' i]
        exact map_map X (SimplexCategory.Hom.ext_one_left _ _) _
      · exact (map_map X rfl _).trans (hSe i a)
      · exact map_val ω₀ _ _ (SimplexCategory.Hom.ext_zero_left _ _)
      · rw [← hx]
        exact map_val ω₀ _ _ (SimplexCategory.Hom.ext_zero_left _ _)
      · exact h₄' _ _
      · obtain ⟨c, hc⟩ := (mem_boundary_iff_notMem_range _).1 hθ
        refine mem_horn c fun l => ?_
        fin_cases l
        exacts [fun h => hc ⟨0, Fin.castSucc_injective _ h⟩,
          fun h => hc ⟨1, Fin.castSucc_injective _ h⟩, (Fin.castSucc_ne_last _).symm]
      · exact (map_val _ _ _ (hT a)).trans (h₃' i _ hθ _)
      · rw [← h₂' i]
        exact map_val _ _ _ (SimplexCategory.Hom.ext_one_left _ _)
      · exact map_val _ _ _ (SimplexCategory.Hom.ext_one_left _ _)
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      have h := SimplexCategory.Hom.ext_one_left
        (SimplexCategory.mkOfLe a b hab ≫ SimplexCategory.δ (Fin.last (k + 1)))
        (SimplexCategory.mkOfLe a.castSucc b.castSucc hab) (hδ a) (hδ b)
      exact (map_map X h _).symm.trans ((congrArg _ hω).trans (map_val _ _ _ h))
  refine ⟨SSet.yonedaEquiv.symm ω, hom_ext_edges fun z => ?_, ?_, fun i =>
    ⟨SSet.yonedaEquiv.symm (S i), hom_ext_edges fun z => ?_, ?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := z
    exact hωω₀ (stdSimplex.objEquiv z) hz
  · rw [yonedaEquiv_symm_comp, hωp]
  · obtain ⟨z, hz⟩ := z
    obtain ⟨a, b, hab, rfl⟩ : ∃ a b hab,
        z = stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab) :=
      ⟨(stdSimplex.objEquiv z).toOrderHom 0, (stdSimplex.objEquiv z).toOrderHom 1,
        (stdSimplex.objEquiv z).toOrderHom.monotone (Fin.zero_le 1),
          stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext_one_left _ _)⟩
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last =>
        have h := SimplexCategory.Hom.ext_one_left (SimplexCategory.σ 0 ≫
          SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ (Fin.last _)) (SimplexCategory.mkOfLe _ _ hab)
        have h' : X.map (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ (Fin.last _)).op (S i) =
            val (σ i) _ hw := by
          refine (map_map X (SimplexCategory.Hom.ext_zero_left (SimplexCategory.δ 0 ≫
            SimplexCategory.mkOfSucc (Fin.last (k + 1))) _) _).symm.trans ?_
          rw [hS' i, ← h₂' i]
          exact map_val _ _ _ (SimplexCategory.Hom.ext_zero_left _ _)
        exact (map_map X h _).symm.trans ((congrArg _ h').trans (map_val _ _ _ h))
      | cast a =>
        exact (congrArg (fun θ : ⦋1⦌ ⟶ ⦋k + 2⦌ => X.map θ.op (S i))
          (SimplexCategory.Hom.ext_one_left _ _)).trans (hSe i a)
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      have h := SimplexCategory.Hom.ext_one_left
        (SimplexCategory.mkOfLe a b hab ≫ SimplexCategory.δ (Fin.last (k + 2)))
        (SimplexCategory.mkOfLe a.castSucc b.castSucc hab) (hδ' a) (hδ' b)
      have hθ : stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab) ∈
          (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
        obtain ⟨c, hcl, hc⟩ := (mem_horn_iff_notMem_range _ _).1 hz
        obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 hcl
        refine mem_boundary c fun l h => hc ⟨l, ?_⟩
        rw [← h]
        fin_cases l <;> rfl
      refine (map_map X h _).symm.trans ((congrArg _ (hS i)).trans ((hωω₀ _ hθ).trans ?_))
      exact (h₃ i _ ⟨_, hθ⟩ ⟨_, hz⟩ (congrArg stdSimplex.objEquiv.symm h.symm)).symm
  · rw [yonedaEquiv_symm_comp, hSp]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, hS]

end Product

section Categories

variable {D E : Type u} [Category.{u} D] [Category.{u} E]

/-- Morphisms with the same edge are equal. -/
theorem mk₁_injective {x y : D} {a b : x ⟶ y}
    (h : ComposableArrows.mk₁ a = ComposableArrows.mk₁ b) : a = b :=
  eq_of_heq (congr_arg_heq (fun s : ComposableArrows D 1 => s.hom) h)

/-- Three morphisms bound a 2-simplex of the nerve exactly when they form a commutative
triangle. -/
theorem exists_triangle_iff {x y z : D} (a : x ⟶ y) (b : y ⟶ z) (c : x ⟶ z) :
    (∃ s : (nerve D) _⦋2⦌, (nerve D).δ 2 s = ComposableArrows.mk₁ a ∧
      (nerve D).δ 0 s = ComposableArrows.mk₁ b ∧ (nerve D).δ 1 s = ComposableArrows.mk₁ c) ↔
      a ≫ b = c := by
  constructor
  · rintro ⟨s, h₂, h₀, h₁⟩
    obtain rfl : s = ComposableArrows.mk₂ a b := by
      refine ext_last (h₂.trans (nerve.δ₂_mk₂_eq a b).symm) ?_
      rw [show SimplexCategory.mkOfSucc (Fin.last 1) = SimplexCategory.δ 0 from
        SimplexCategory.mkOfSucc_one_eq_δ]
      exact h₀.trans (nerve.δ₀_mk₂_eq a b).symm
    exact mk₁_injective ((nerve.δ₁_mk₂_eq a b).symm.trans h₁)
  · rintro rfl
    exact ⟨ComposableArrows.mk₂ a b, nerve.δ₂_mk₂_eq a b, nerve.δ₀_mk₂_eq a b,
      nerve.δ₁_mk₂_eq a b⟩

/-- The source of the edge of a morphism. -/
theorem δ_one_mk₁ {x y : D} (a : x ⟶ y) :
    (nerve D).δ 1 (ComposableArrows.mk₁ a) = ComposableArrows.mk₀ x :=
  ComposableArrows.ext₀ rfl

/-- The target of the edge of a morphism. -/
theorem δ_zero_mk₁ {x y : D} (a : x ⟶ y) :
    (nerve D).δ 0 (ComposableArrows.mk₁ a) = ComposableArrows.mk₀ y :=
  ComposableArrows.ext₀ rfl

/-- An edge of the nerve between two objects is a morphism. -/
theorem exists_eq_mk₁ {x y : D} {e : (nerve D) _⦋1⦌}
    (h₁ : (nerve D).δ 1 e = ComposableArrows.mk₀ x)
    (h₀ : (nerve D).δ 0 e = ComposableArrows.mk₀ y) :
    ∃ a : x ⟶ y, e = ComposableArrows.mk₁ a := by
  obtain ⟨x', y', a, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : x' = x := congrArg (fun s : ComposableArrows D 0 => s.obj 0) h₁
  obtain rfl : y' = y := congrArg (fun s : ComposableArrows D 0 => s.obj 0) h₀
  exact ⟨a, rfl⟩

/-- A functor sends the edge of a morphism to the edge of its image. -/
theorem nerveMap_mk₁ (P : D ⥤ E) {x y : D} (a : x ⟶ y) :
    (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ a) = ComposableArrows.mk₁ (P.map a) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Morphisms `f i : x ⟶ c i` exhibit `x` as a product relative to a functor `P` if a family of
morphisms into the `c i` over a morphism into `P x` is the same as a morphism into `x`. -/
theorem isDiscreteRelativeLimit_nerveMap (P : D ⥤ E) {x : D} {n : ℕ} {c : Fin n → D}
    (f : ∀ i, x ⟶ c i) (hf : ∀ ⦃y : D⦄ (w : P.obj y ⟶ P.obj x) (g : ∀ i, y ⟶ c i),
      (∀ i, w ≫ P.map (f i) = P.map (g i)) → ∃! h : y ⟶ x, P.map h = w ∧ ∀ i, h ≫ f i = g i) :
    IsDiscreteRelativeLimit (nerveMap P) (ComposableArrows.mk₀ x : (nerve D) _⦋0⦌)
      fun i => (ComposableArrows.mk₁ (f i) : (nerve D) _⦋1⦌) := by
  refine isDiscreteRelativeLimit (fun i => δ_one_mk₁ (f i)) fun y w g t h₁ h₀ h => ?_
  obtain ⟨y, rfl⟩ := ComposableArrows.mk₀_surjective y
  obtain ⟨w, rfl⟩ := exists_eq_mk₁ (x := P.obj y) (y := P.obj x)
    (h₁.trans (ComposableArrows.ext₀ rfl)) (h₀.trans (ComposableArrows.ext₀ rfl))
  choose g' hg using fun i => exists_eq_mk₁ (h i).1 ((h i).2.1.trans (δ_zero_mk₁ _))
  obtain rfl : g = fun i => ComposableArrows.mk₁ (g' i) := funext hg
  obtain ⟨k, ⟨hk, hk'⟩, huniq⟩ := hf w g' fun i => (exists_triangle_iff _ _ _).1
    ⟨t i, (h i).2.2.1, (h i).2.2.2.1.trans (nerveMap_mk₁ P _),
      (h i).2.2.2.2.trans (nerveMap_mk₁ P _)⟩
  refine ⟨ComposableArrows.mk₁ k, ⟨⟨δ_one_mk₁ _, δ_zero_mk₁ _, (nerveMap_mk₁ P k).trans
    (congrArg _ hk)⟩, fun i => (exists_triangle_iff _ _ _).2 (hk' i)⟩, ?_⟩
  rintro l ⟨⟨hl₁, hl₀, hl⟩, hl'⟩
  obtain ⟨l, rfl⟩ := exists_eq_mk₁ hl₁ hl₀
  exact congrArg _ (huniq l ⟨mk₁_injective ((nerveMap_mk₁ P l).symm.trans hl), fun i =>
    (exists_triangle_iff _ _ _).1 (hl' i)⟩)

end Categories

end ComplementaryLemmas.NerveOperads
