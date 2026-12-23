import Canon.AlgebraicTopology.SimplicialSet.Bisimplicial
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Attachments
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# The diagonal of a levelwise weak equivalence of bisimplicial sets

A map of bisimplicial sets that is a weak equivalence in every degree of one direction is a weak
equivalence on diagonals. For a levelwise injective map the diagonal of the target is exhausted
by attaching the prisms of its nondegenerate rows; the general case follows by adding a
contractible hull to the target.

## Main results

* `CobordismGeneral.isWeakEquivalence_latching`: the latching inclusion is a weak equivalence.
* `CobordismGeneral.isWeakEquivalence_diagonal_map`: the diagonal lemma.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat

namespace CobordismGeneral

variable {F G : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (η : F ⟶ G)

/-- The part of a row of `G` that comes from `F` or is degenerate along one of the first `i`
degeneracies. -/
def latching : ∀ (m : ℕ), ℕ → (G.obj (op ⦋m⦌)).Subcomplex
  | 0, _ => SSet.Subcomplex.range (η.app _)
  | m + 1, i => SSet.Subcomplex.range (η.app _) ⊔
      ⨆ j : Fin (m + 1), ⨆ _ : (j : ℕ) < i,
        SSet.Subcomplex.range (G.map (SimplexCategory.σ j).op)

/-- The membership in the latching part of a positive row. -/
theorem mem_latching_succ {m i : ℕ} {l : SimplexCategoryᵒᵖ}
    {y : (G.obj (op ⦋m + 1⦌)).obj l} :
    y ∈ (latching η (m + 1) i).obj l ↔ y ∈ Set.range ((η.app _).app l) ∨
      ∃ j : Fin (m + 1), (j : ℕ) < i ∧
        y ∈ Set.range ((G.map (SimplexCategory.σ j).op).app l) := by
  simp [latching]

/-- The latching parts grow. -/
theorem latching_mono (m : ℕ) : Monotone (latching η m) := by
  intro i i' h l y hy
  match m with
  | 0 => exact hy
  | m + 1 =>
    obtain hy | ⟨j, hj, hy⟩ := (mem_latching_succ η).1 hy
    · exact (mem_latching_succ η).2 (Or.inl hy)
    · exact (mem_latching_succ η).2 (Or.inr ⟨j, hj.trans_le h, hy⟩)

/-- The rows composed along two operators. -/
theorem map_op_comp_apply {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (l : SimplexCategoryᵒᵖ) (y : (G.obj (op c)).obj l) :
    (G.map (f ≫ g).op).app l y = (G.map f.op).app l ((G.map g.op).app l y) := by
  rw [op_comp, G.map_comp]
  rfl

/-- The rows along a composite that is the identity. -/
theorem map_op_apply_of_comp_eq_id {a b : SimplexCategory} {f : a ⟶ b} {g : b ⟶ a}
    (h : f ≫ g = 𝟙 a) (l : SimplexCategoryᵒᵖ) (y : (G.obj (op a)).obj l) :
    (G.map f.op).app l ((G.map g.op).app l y) = y := by
  rw [← map_op_comp_apply, h, op_id, G.map_id]
  rfl

/-- The map of rows commutes with an operator, on simplices. -/
theorem naturality_rows_apply {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b) (l : SimplexCategoryᵒᵖ)
    (w : (F.obj a).obj l) :
    (η.app b).app l ((F.map g).app l w) = (G.map g).app l ((η.app a).app l w) :=
  congrArg (fun φ : F.obj a ⟶ G.obj b => φ.app l w) (η.naturality g)

/-- A degeneracy pulls the latching part back to the latching part one degree lower. -/
theorem preimage_latching (m : ℕ) (i : Fin (m + 1)) :
    (latching η (m + 1) i).preimage (G.map (SimplexCategory.σ i).op) = latching η m i := by
  refine Subfunctor.ext (funext fun l => Set.ext fun y => ?_)
  have hF : ∀ w : (F.obj (op ⦋m⦌)).obj l, (G.map (SimplexCategory.σ i).op).app l
      ((η.app (op ⦋m⦌)).app l w) ∈ Set.range ((η.app (op ⦋m + 1⦌)).app l) := fun w =>
    ⟨(F.map (SimplexCategory.σ i).op).app l w,
      naturality_rows_apply η _ l w⟩
  show (G.map (SimplexCategory.σ i).op).app l y ∈ (latching η (m + 1) i).obj l ↔ _
  rw [mem_latching_succ]
  constructor
  · rintro (⟨w, hw⟩ | ⟨j, hj, w, hw⟩)
    · have : y = (η.app (op ⦋m⦌)).app l ((F.map (SimplexCategory.δ i.succ).op).app l w) := by
        rw [← map_op_apply_of_comp_eq_id SimplexCategory.δ_comp_σ_succ l y, ← hw]
        exact (naturality_rows_apply η (SimplexCategory.δ i.succ).op l w).symm
      match m with
      | 0 => exact ⟨_, this.symm⟩
      | m + 1 => exact (mem_latching_succ η).2 (Or.inl ⟨_, this.symm⟩)
    · match m with
      | 0 => omega
      | m + 1 =>
        let j' : Fin (m + 1) := ⟨j, by omega⟩
        have hj' : j = j'.castSucc := Fin.ext rfl
        refine (mem_latching_succ η).2 (Or.inr ⟨j', hj,
          (G.map (SimplexCategory.δ i).op).app l w, ?_⟩)
        rw [← map_op_apply_of_comp_eq_id SimplexCategory.δ_comp_σ_succ l y, ← hw, hj',
          ← map_op_comp_apply, ← map_op_comp_apply,
          SimplexCategory.δ_comp_σ_of_gt (show j'.castSucc < i from hj)]
  · intro hy
    match m with
    | 0 =>
      obtain ⟨w, rfl⟩ := hy
      exact Or.inl (hF w)
    | m + 1 =>
      obtain ⟨w, rfl⟩ | ⟨j, hj, w, rfl⟩ := (mem_latching_succ η).1 hy
      · exact Or.inl (hF w)
      · let i' : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
        have hi : i = i'.succ := Fin.ext (show (i : ℕ) = (i : ℕ) - 1 + 1 by omega)
        refine Or.inr ⟨j.castSucc, hj, (G.map (SimplexCategory.σ i').op).app l w, ?_⟩
        rw [hi, ← map_op_comp_apply, ← map_op_comp_apply,
          SimplexCategory.σ_comp_σ (show j ≤ i' from Fin.mk_le_mk.2 (by omega))]

/-- The range in a row includes by a weak equivalence. -/
theorem isWeakEquivalence_latching_zero [∀ m, Mono (η.app m)]
    (hη : ∀ m, IsWeakEquivalence (η.app m)) :
    ∀ m, IsWeakEquivalence (latching η m 0).ι := by
  intro m
  have hr : IsWeakEquivalence (SSet.Subcomplex.range (η.app (op ⦋m⦌))).ι :=
    (isWeakEquivalence_of_isIso
      (SSet.Subcomplex.toRange (η.app (op ⦋m⦌)))).of_comp_left
        ((SSet.Subcomplex.toRange_ι _).symm ▸ hη _)
  match m with
  | 0 => exact hr
  | m + 1 =>
    have e : latching η (m + 1) 0 = SSet.Subcomplex.range (η.app _) := by simp [latching]
    exact e ▸ hr

/-- The latching inclusion of a levelwise injective weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_homOfLE_latching [∀ m, Mono (η.app m)]
    (hη : ∀ m, IsWeakEquivalence (η.app m)) (i : ℕ) :
    ∀ m, IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (latching_mono η m (Nat.zero_le i))) := by
  induction i with
  | zero => exact fun m => isWeakEquivalence_id _
  | succ i ih =>
    intro m
    have key : IsWeakEquivalence
        (SSet.Subcomplex.homOfLE (latching_mono η m (Nat.le_succ i))) := by
      match m with
      | 0 => exact isWeakEquivalence_id _
      | m + 1 =>
        by_cases hi : i < m + 1
        · have e : latching η (m + 1) (i + 1) = latching η (m + 1) i ⊔
              SSet.Subcomplex.range (G.map (SimplexCategory.σ ⟨i, hi⟩).op) := by
            refine Subfunctor.ext (funext fun l => Set.ext fun y => ?_)
            show y ∈ (latching η (m + 1) (i + 1)).obj l ↔
              y ∈ (latching η (m + 1) i).obj l ∪
                Set.range ((G.map (SimplexCategory.σ ⟨i, hi⟩).op).app l)
            rw [Set.mem_union, mem_latching_succ, mem_latching_succ]
            constructor
            · rintro (h | ⟨j, hj, h⟩)
              · exact Or.inl (Or.inl h)
              · obtain hj | hj := Nat.lt_succ_iff_lt_or_eq.1 hj
                · exact Or.inl (Or.inr ⟨j, hj, h⟩)
                · exact Or.inr ((Fin.ext hj : j = ⟨i, hi⟩) ▸ h)
            · rintro ((h | ⟨j, hj, h⟩) | h)
              · exact Or.inl h
              · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self i), h⟩
              · exact Or.inr ⟨⟨i, hi⟩, Nat.lt_succ_self i, h⟩
          have hp : IsWeakEquivalence ((latching η (m + 1) i).preimage
              (G.map (SimplexCategory.σ ⟨i, hi⟩).op)).ι := by
            rw [preimage_latching η m ⟨i, hi⟩]
            refine (ih m).of_comp_left ?_
            rw [SSet.Subcomplex.homOfLE_ι]
            exact isWeakEquivalence_latching_zero η hη m
          have := isWeakEquivalence_homOfLE_of_attach (G.map (SimplexCategory.σ ⟨i, hi⟩).op)
            (latching η (m + 1) i) (fun l x y _ h => by
              rw [← map_op_apply_of_comp_eq_id SimplexCategory.δ_comp_σ_succ l x, h,
                map_op_apply_of_comp_eq_id SimplexCategory.δ_comp_σ_succ l y]) hp
          rw [← SSet.Subcomplex.homOfLE_comp le_sup_left e.ge]
          exact this.comp (isWeakEquivalence_of_isIso
            (SSet.Subcomplex.eqToIso e.symm).hom)
        · have e : latching η (m + 1) i = latching η (m + 1) (i + 1) := by
            refine le_antisymm (latching_mono η _ (Nat.le_succ i)) fun l y hy => ?_
            obtain hy | ⟨j, -, hy⟩ := (mem_latching_succ η).1 hy
            · exact (mem_latching_succ η).2 (Or.inl hy)
            · exact (mem_latching_succ η).2 (Or.inr ⟨j, by omega, hy⟩)
          exact isWeakEquivalence_of_isIso (SSet.Subcomplex.eqToIso e).hom
    rw [← SSet.Subcomplex.homOfLE_comp (latching_mono η m (Nat.zero_le i))
      (latching_mono η m (Nat.le_succ i))]
    exact (ih m).comp key

/-- The union of a row of `F` with all degenerate simplices of the row includes by a weak
equivalence. -/
theorem isWeakEquivalence_latching [∀ m, Mono (η.app m)]
    (hη : ∀ m, IsWeakEquivalence (η.app m)) (m : ℕ) :
    IsWeakEquivalence (latching η m m).ι := by
  refine (isWeakEquivalence_homOfLE_latching η hη m m).of_comp_left ?_
  rw [SSet.Subcomplex.homOfLE_ι]
  exact isWeakEquivalence_latching_zero η hη m

/-- The column of a bisimplicial set at a second degree, as a simplicial set. -/
abbrev column (G : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (l : SimplexCategoryᵒᵖ) : SSet.{u} :=
  G ⋙ (evaluation _ _).obj l

/-- A simplex outside the latching part is nondegenerate in its column. -/
theorem mem_nonDegenerate_of_notMem_latching {m : ℕ} {l : SimplexCategoryᵒᵖ}
    {y : (G.obj (op ⦋m⦌)).obj l} (hy : y ∉ (latching η m m).obj l) :
    y ∈ (column G l).nonDegenerate m := by
  match m with
  | 0 => simp
  | m + 1 =>
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
    intro hd
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hd
    exact hy ((mem_latching_succ η).2 (Or.inr ⟨j, j.2, hj⟩))

variable (G) in
/-- The prism of the row of degree `m` in the diagonal. -/
def prism (m : ℕ) :
    G.obj (op ⦋m⦌) ⊗ Δ[m] ⟶ BisSet.diagonal.obj (Functor.uncurry.obj G) where
  app l := TypeCat.ofHom fun p => (G.map (SSet.stdSimplex.objEquiv p.2).op).app l p.1
  naturality l l' g := by
    ext ⟨y, θ⟩
    show (G.map (g.unop ≫ SSet.stdSimplex.objEquiv θ).op).app l'
        ((G.obj (op ⦋m⦌)).map g y) =
      (G.obj l').map g ((G.map g).app l ((G.map (SSet.stdSimplex.objEquiv θ).op).app l y))
    rw [NatTrans.naturality_apply, map_op_comp_apply]
    rfl

/-- The diagonal of `F` together with the prisms of the rows of degree less than `k`. -/
def diagonalSkeleton : ℕ → (BisSet.diagonal.obj (Functor.uncurry.obj G)).Subcomplex
  | 0 => SSet.Subcomplex.range (BisSet.diagonal.map (Functor.uncurry.map η))
  | k + 1 => diagonalSkeleton k ⊔ SSet.Subcomplex.range (prism G k)

/-- The membership in the skeleta of the diagonal. -/
theorem mem_diagonalSkeleton {k : ℕ} {l : SimplexCategoryᵒᵖ} {z : (G.obj l).obj l} :
    z ∈ (diagonalSkeleton η k).obj l ↔ z ∈ Set.range ((η.app l).app l) ∨
      ∃ m < k, ∃ (y : (G.obj (op ⦋m⦌)).obj l) (θ : l.unop ⟶ ⦋m⦌),
        (G.map θ.op).app l y = z := by
  induction k with
  | zero => simp [diagonalSkeleton]; rfl
  | succ k ih =>
    show z ∈ (diagonalSkeleton η k).obj l ∪ Set.range ((prism G k).app l) ↔ _
    refine (or_congr ih Iff.rfl).trans ?_
    constructor
    · rintro ((h | ⟨m, hm, h⟩) | ⟨⟨y, θ⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨m, by omega, h⟩
      · exact Or.inr ⟨k, Nat.lt_succ_self k, y, SSet.stdSimplex.objEquiv θ, h⟩
    · rintro (h | ⟨m, hm, y, θ, h⟩)
      · exact Or.inl (Or.inl h)
      · obtain hm | rfl := Nat.lt_succ_iff_lt_or_eq.1 hm
        · exact Or.inl (Or.inr ⟨m, hm, y, θ, h⟩)
        · exact Or.inr ⟨(y, SSet.stdSimplex.objEquiv.symm θ),
          (congrArg (fun f => (G.map (Quiver.Hom.op f)).app l y)
            (Equiv.apply_symm_apply _ θ)).trans h⟩

/-- A surjective operator carries a simplex outside the latching part out of the skeleton. -/
theorem notMem_diagonalSkeleton {m : ℕ} {l : SimplexCategoryᵒᵖ}
    {y : (G.obj (op ⦋m⦌)).obj l} (hy : y ∉ (latching η m m).obj l)
    (θ : l.unop ⟶ ⦋m⦌) [Epi θ] :
    (G.map θ.op).app l y ∉ (diagonalSkeleton η m).obj l := by
  obtain ⟨⟨hs⟩⟩ := isSplitEpi_of_epi θ
  rw [mem_diagonalSkeleton]
  rintro (⟨w, hw⟩ | ⟨k, hk, y', θ', h⟩)
  · have e : y = (η.app (op ⦋m⦌)).app l ((F.map hs.section_.op).app l w) := by
      rw [← map_op_apply_of_comp_eq_id hs.id l y, ← hw]
      exact (naturality_rows_apply η hs.section_.op l w).symm
    match m with
    | 0 => exact hy ⟨_, e.symm⟩
    | m + 1 => exact hy ((mem_latching_succ η).2 (Or.inl ⟨_, e.symm⟩))
  · have hd : y ∈ (column G l).degenerate m := by
      refine ⟨k, hk, hs.section_ ≫ θ', y', ?_⟩
      rw [← map_op_apply_of_comp_eq_id hs.id l y, ← h, ← map_op_comp_apply]
      rfl
    exact (SSet.mem_degenerate_iff_notMem_nonDegenerate (X := column G l) y).1 hd
      (mem_nonDegenerate_of_notMem_latching η hy)

/-- The skeleton pulls back along a prism to the union of the latching part and the boundary. -/
theorem preimage_diagonalSkeleton (m : ℕ) :
    (diagonalSkeleton η m).preimage (prism G m) = (latching η m m).unionProd ∂Δ[m] := by
  refine Subfunctor.ext (funext fun l => Set.ext fun ⟨y, θ⟩ => ?_)
  show (G.map (SSet.stdSimplex.objEquiv θ).op).app l y ∈ (diagonalSkeleton η m).obj l ↔ _
  refine Iff.trans ?_ (SSet.Subcomplex.mem_unionProd_iff _ _ (y, θ)).symm
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : Epi (SSet.stdSimplex.objEquiv θ) :=
      SimplexCategory.epi_iff_surjective.2 (not_not.1 hn.1)
    exact notMem_diagonalSkeleton η hn.2 _ h
  · rintro (hθ | hy)
    · rw [mem_diagonalSkeleton]
      have hθ' : ¬ Epi (SSet.stdSimplex.objEquiv θ) :=
        fun h => hθ (SimplexCategory.epi_iff_surjective.1 h)
      generalize SSet.stdSimplex.objEquiv θ = f at hθ'
      have hlen : (image f).len < m := by
        refine lt_of_le_of_ne (SimplexCategory.len_le_of_mono (image.ι f)) fun e => hθ' ?_
        have : IsIso (image.ι f) := (SimplexCategory.isIso_iff_of_mono _).2 e
        rw [← image.fac f]
        infer_instance
      refine Or.inr ⟨(image f).len, hlen, (G.map (image.ι f).op).app l y,
        factorThruImage f, ?_⟩
      rw [← map_op_comp_apply]
      exact congrArg (fun g => (G.map (Quiver.Hom.op g)).app l y) (image.fac f)
    · rw [mem_diagonalSkeleton]
      have hF : ∀ w, y = (η.app (op ⦋m⦌)).app l w →
          (G.map (SSet.stdSimplex.objEquiv θ).op).app l y ∈ Set.range ((η.app l).app l) :=
        fun w hw => ⟨(F.map (SSet.stdSimplex.objEquiv θ).op).app l w,
          hw ▸ naturality_rows_apply η _ l w⟩
      match m with
      | 0 =>
        obtain ⟨w, hw⟩ := hy
        exact Or.inl (hF w hw.symm)
      | m + 1 =>
        obtain ⟨w, hw⟩ | ⟨j, -, y', hy'⟩ := (mem_latching_succ η).1 hy
        · exact Or.inl (hF w hw.symm)
        · refine Or.inr ⟨m, Nat.lt_succ_self m, y',
            SSet.stdSimplex.objEquiv θ ≫ SimplexCategory.σ j, ?_⟩
          rw [map_op_comp_apply]
          exact congrArg _ hy'

/-- The diagonal of a levelwise injective weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_diagonal_map_of_mono [∀ m, Mono (η.app m)]
    (hη : ∀ m, IsWeakEquivalence (η.app m)) :
    IsWeakEquivalence (BisSet.diagonal.map (Functor.uncurry.map η)) := by
  have step : ∀ k, IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (le_sup_left : diagonalSkeleton η k ≤ diagonalSkeleton η (k + 1))) := by
    intro k
    refine isWeakEquivalence_homOfLE_of_attach (prism G k) (diagonalSkeleton η k) ?_ ?_
    · intro l ⟨y, θ⟩ ⟨y', θ'⟩ hy h
      have hmem : ∀ q, (prism G k).app l q ∉ (diagonalSkeleton η k).obj l →
          q ∉ ((latching η k k).unionProd ∂Δ[k]).obj l := fun q hq hq' =>
        hq (show q ∈ ((diagonalSkeleton η k).preimage (prism G k)).obj l by
          rwa [preimage_diagonalSkeleton η k])
      have h₁ := hmem (y, θ) hy
      have h₂ := hmem (y', θ') (h ▸ hy)
      replace h₁ := mt (SSet.Subcomplex.mem_unionProd_iff _ _ (y, θ)).2 h₁
      replace h₂ := mt (SSet.Subcomplex.mem_unionProd_iff _ _ (y', θ')).2 h₂
      push Not at h₁ h₂
      have : Epi (SSet.stdSimplex.objEquiv θ) :=
        SimplexCategory.epi_iff_surjective.2 (not_not.1 h₁.1)
      have hy₁ := mem_nonDegenerate_of_notMem_latching η h₁.2
      have hy₂ := mem_nonDegenerate_of_notMem_latching η h₂.2
      let f : ⦋l.unop.len⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv θ
      let f' : ⦋l.unop.len⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv θ'
      have : Epi f := this
      obtain rfl : y = y' := congrArg Subtype.val
        ((column G l).unique_nonDegenerate_simplex _ f ⟨y, hy₁⟩ rfl f' ⟨y', hy₂⟩ h)
      obtain rfl : θ = θ' := SSet.stdSimplex.objEquiv.injective
        ((column G l).unique_nonDegenerate_map _ f ⟨y, hy₁⟩ rfl f' ⟨y, hy₂⟩ h)
      rfl
    · rw [preimage_diagonalSkeleton η k]
      exact (isWeakEquivalence_latching η hη k).unionProd_ι _
  have h0 : IsWeakEquivalence (diagonalSkeleton η 0).ι :=
    isWeakEquivalence_ι_of_chain (diagonalSkeleton η) (fun k => le_sup_left)
      (fun l z => ⟨l.unop.len + 1, (mem_diagonalSkeleton η).2 (Or.inr
        ⟨l.unop.len, Nat.lt_succ_self _, z, 𝟙 _, by
          show (G.map (𝟙 l.unop).op).app l z = z
          rw [op_id, G.map_id]
          rfl⟩)⟩) step
  have : Mono (BisSet.diagonal.map (Functor.uncurry.map η)) := by
    rw [NatTrans.mono_iff_mono_app]
    intro l
    exact (inferInstance : Mono ((η.app l).app l))
  rw [← SSet.Subcomplex.toRange_ι (BisSet.diagonal.map (Functor.uncurry.map η))]
  exact (isWeakEquivalence_of_isIso _).comp h0

/-- A map of bisimplicial sets that is a weak equivalence in every degree of the first direction
is a weak equivalence on diagonals. -/
theorem isWeakEquivalence_diagonal_map (hη : ∀ m, IsWeakEquivalence (η.app m)) :
    IsWeakEquivalence (BisSet.diagonal.map (Functor.uncurry.map η)) := by
  let E : SimplexCategoryᵒᵖ ⥤ SSet.{u} := F ⋙ hull
  let i : F ⟶ G ⊗ E := lift η (Functor.whiskerLeft F toHull)
  have hfst : ∀ m, IsWeakEquivalence ((fst G E).app m) := fun m => by
    show IsWeakEquivalence (fst (G.obj m) (hull.obj (F.obj m)))
    rw [← whiskerLeft_toUnit_comp_rightUnitor_hom]
    exact ((isWeakEquivalence_toUnit_hull _).tensor_left _).comp
      (isWeakEquivalence_of_isIso _)
  have hi : ∀ m, IsWeakEquivalence (i.app m) := fun m =>
    (hfst m).of_comp_right (show IsWeakEquivalence (i.app m ≫ (fst G E).app m) by
      have e : i.app m ≫ (fst G E).app m = η.app m := by ext l x; rfl
      rw [e]
      exact hη m)
  have : ∀ m, Mono (i.app m) := fun m => by
    rw [NatTrans.mono_iff_mono_app]
    intro l
    rw [mono_iff_injective]
    exact fun x y h => injective_toHull_app (F.obj m) l (congrArg Prod.snd h)
  have hE : IsWeakEquivalence (toUnit (BisSet.diagonal.obj (Functor.uncurry.obj E))) :=
    isWeakEquivalence_toUnit_of_contraction
      { app := fun _ => TypeCat.ofHom fun _ _ _ => none }
      { app := fun l => (hullContraction (F.obj l)).app l
        naturality := fun l l' g => by
          ext ⟨r, t⟩
          show (hullContraction (F.obj l')).app l'
              ((hull.obj (F.obj l')).map g ((hull.map (F.map g)).app l r),
                (Δ[1] : SSet.{u}).map g t) =
            (hull.obj (F.obj l')).map g ((hull.map (F.map g)).app l
              ((hullContraction (F.obj l)).app l (r, t)))
          exact (NatTrans.naturality_apply (hullContraction (F.obj l')) g
              (((hull.map (F.map g)).app l r, t) : (hull.obj (F.obj l') ⊗ Δ[1]).obj l)).trans
            (congrArg ((hull.obj (F.obj l')).map g)
              (hullContraction_naturality (F.map g) l r t)) }
      (by ext l r; exact congrArg (fun φ => φ.app l r) (ι₀_hullContraction (F.obj l)))
      (by ext l r; exact ι₁_hullContraction_app (F.obj l) l r)
  have hd := isWeakEquivalence_diagonal_map_of_mono i hi
  let D : SSet.{u} := BisSet.diagonal.obj (Functor.uncurry.obj G)
  let D' : SSet.{u} := BisSet.diagonal.obj (Functor.uncurry.obj E)
  have hp : IsWeakEquivalence (fst D D') := by
    rw [← whiskerLeft_toUnit_comp_rightUnitor_hom]
    exact (hE.tensor_left _).comp (isWeakEquivalence_of_isIso _)
  exact hd.comp hp

end CobordismGeneral
