import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.RightCut
import Canon.CategoryTheory.Omega.Basic.OppositeSimplices.Reversal
/-!
# Relabelling by the reversed order

The permutation that reverses the order of the points, as an isomorphism in the associative operad,
and its effect on the algebras and modules that are formed with the cut functors.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace CategoryTheory

/-- The relabelling `⟨n⟩ → ⟨n⟩` of `Assoc⊗`, `i ↦ n + 1 - i` (on `Fin n`: `Fin.rev`), each fibre
the one point `n + 1 - j`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def Ass.revRelabel (n : ℕ) : Ass.Hom n n where
  toFinPointed := FinPointed.ofPartial fun i => some i.rev
  fibre j := [j.rev]
  nodup _ := List.nodup_singleton _
  mem_fibre i j := by
    change i ∈ [j.rev] ↔ some i.rev = some j
    rw [List.mem_singleton, Option.some_inj]
    constructor
    · rintro rfl; exact Fin.rev_rev j
    · rintro rfl; exact (Fin.rev_rev i).symm

/-- The relabelling is an involution: `revRelabel ≫ revRelabel = 𝟙`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem Ass.revRelabel_comp_self (n : ℕ) :
    ((Ass.revRelabel n : (show Assoc from n) ⟶ (show Assoc from n)) ≫ Ass.revRelabel n) =
      𝟙 (show Assoc from n) := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun j => ?_)
  · cases o with
    | none => rfl
    | some k => exact congrArg some (Fin.rev_rev k)
  · change [j.rev].flatMap (fun k => [k.rev]) = [j]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.rev_rev]

/-- The relabelling as an isomorphism `⟨n⟩ ≅ ⟨n⟩` of `Assoc⊗`, its own inverse.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def Ass.revRelabelIso (n : ℕ) : (show Assoc from n) ≅ (show Assoc from n) where
  hom := Ass.revRelabel n
  inv := Ass.revRelabel n
  hom_inv_id := Ass.revRelabel_comp_self n
  inv_hom_id := Ass.revRelabel_comp_self n

end CategoryTheory

namespace SimplexCategory

open CategoryTheory

/-- The threshold of `rev α` at `k + 1` and that of `α` at `rev k + 1` add up to `m + 1`.

See more: Lurie, Higher Algebra, Construction 4.1.2.9, pdf p. 462.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem cutThreshold_rev_add {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin n) :
    cutThreshold (SimplexCategory.rev.map (Hom.mk α : ⦋m⦌ ⟶ ⦋n⦌)).toOrderHom (k.val + 1) +
      cutThreshold α (k.rev.val + 1) = m + 1 := by
  have hre : cutThreshold (SimplexCategory.rev.map (Hom.mk α : ⦋m⦌ ⟶ ⦋n⦌)).toOrderHom
      (k.val + 1) =
        (Finset.univ.filter fun x : Fin (m + 1) => ¬ (α x).val < k.rev.val + 1).card := by
    refine Finset.card_nbij' Fin.rev Fin.rev ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := hx.2
      have hb := (α x.rev).isLt
      change ((α x.rev).rev).val < k.val + 1 at h1
      rw [Fin.val_rev] at h1
      rw [Fin.val_rev]
      omega
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := hx.2
      have hb := (α x).isLt
      change ((α x.rev.rev).rev).val < k.val + 1
      rw [Fin.rev_rev, Fin.val_rev]
      rw [Fin.val_rev] at h1
      omega
    · intro x _; exact Fin.rev_rev x
    · intro x _; exact Fin.rev_rev x
  rw [hre, cutThreshold, add_comm]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- `Cut(rev α)` at `k` is `Cut(α)` at `rev k`, relabelled: on `Fin∗`,
`Cut(rev α) = rev ∘ Cut(α) ∘ rev`.

See more: Lurie, Higher Algebra, Construction 4.1.2.9, pdf p. 462.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem cutMap_rev {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin n) :
    cutMap (SimplexCategory.rev.map (Hom.mk α : ⦋m⦌ ⟶ ⦋n⦌)).toOrderHom k =
      (cutMap α k.rev).map Fin.rev := by
  have h := cutThreshold_rev_add α k
  have hm : (SimplexCategory.rev.obj ⦋m⦌).len = m := rfl
  unfold cutMap
  split_ifs with h1 h2 h2
  · simp only [Option.map_some, Option.some.injEq]
    ext
    rw [Fin.val_rev (n := m)]
    change _ - 1 = m - (_ - 1 + 1)
    omega
  · omega
  · omega
  · rfl

/-- The relabellings are natural: `σ(Cut(rev f)) ≫ η = η ≫ Cut(f)` for a map `f` of `Δᵒᵖ`, where
`η` is the relabelling `i ↦ n + 1 - i`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem cutRev_naturality {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    (SimplexCategory.rev.op ⋙ cutFunctor ⋙ Ass.reverse).map f ≫
        (Ass.revRelabelIso b.unop.len).hom =
      (Ass.revRelabelIso a.unop.len).hom ≫ cutFunctor.map f := by
  have hc : ∀ k, cutMap (SimplexCategory.rev.map
      (Hom.mk f.unop.toOrderHom : ⦋b.unop.len⦌ ⟶ ⦋a.unop.len⦌)).toOrderHom k =
        (cutMap f.unop.toOrderHom k.rev).map Fin.rev := fun k => cutMap_rev _ k
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun j => ?_)
  · cases o with
    | none => rfl
    | some k =>
      change (cutMap (SimplexCategory.rev.map
          (Hom.mk f.unop.toOrderHom : ⦋b.unop.len⦌ ⟶ ⦋a.unop.len⦌)).toOrderHom k).bind
          (fun i => some i.rev) = cutMap f.unop.toOrderHom k.rev
      rw [hc k]
      have hrr : ∀ x : Option (Fin b.unop.len),
          (x.map Fin.rev).bind (fun i => some i.rev) = x := fun x => by
        cases x with
        | none => rfl
        | some i => exact congrArg some (Fin.rev_rev i)
      exact hrr _
  · have hk : ∀ k : Fin a.unop.len, (cutMap (SimplexCategory.rev.map
        (Hom.mk f.unop.toOrderHom : ⦋b.unop.len⦌ ⟶ ⦋a.unop.len⦌)).toOrderHom k.rev =
          some j.rev ↔ cutMap f.unop.toOrderHom k = some j) := fun k => by
      rw [hc k.rev, Fin.rev_rev]
      exact (Option.map_injective Fin.rev_injective).eq_iff (b := some j)
    change [j.rev].flatMap (fun i => ((List.finRange a.unop.len).filter fun k =>
        decide (cutMap (SimplexCategory.rev.map
          (Hom.mk f.unop.toOrderHom : ⦋b.unop.len⦌ ⟶ ⦋a.unop.len⦌)).toOrderHom k =
            some i)).reverse) =
      ((List.finRange a.unop.len).filter fun k =>
        decide (cutMap f.unop.toOrderHom k = some j)).flatMap fun k => [k.rev]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.map_eq_flatMap, ← List.filter_reverse, List.finRange_reverse, List.filter_map]
    congr 1
    exact List.filter_congr fun k _ => decide_eq_decide.2 (hk k)

/-- The natural isomorphism `σ ∘ Cut ∘ rev ≅ Cut` of functors `Δᵒᵖ ⥤ Assoc⊗`: at `[n]` the
relabelling `⟨n⟩ → ⟨n⟩`, `i ↦ n + 1 - i`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def cutRevIso : SimplexCategory.rev.op ⋙ cutFunctor ⋙ Ass.reverse ≅ cutFunctor :=
  NatIso.ofComponents (fun a => Ass.revRelabelIso a.unop.len) fun f => cutRev_naturality f

end SimplexCategory

namespace SSet

open CategoryTheory

/-- `σ : Assoc⊗ → Assoc⊗` is an involution.

See more: Lurie, Higher Algebra, Remark 4.1.1.7, pdf p. 456.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
@[reassoc]
theorem assReverse_comp_self : assReverse.{u} ≫ assReverse = 𝟙 _ := by
  have h : Ass.reverse ⋙ Ass.reverse = 𝟭 Assoc :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
      heq_of_eq (Ass.reverse_map_reverse_map f)
  change uliftFunctor.map (nerveMap (Ass.reverse ⋙ Ass.reverse)) = _
  rw [h]
  rfl

section EndOne

variable {E : SSet.{u}}

/-- The fibre product over `σ ∘ Cut ∘ rev` is `Assoc² = N(Δ)ᵒᵖ ×_{Assoc⊗} E` formed with the reverse
`e ≫ σ` of `e`: `(τ, ε) ↦ (rev τ, ε)`, an isomorphism of simplicial sets.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def endOneRevIso (e : E ⟶ assNerve.{u}) :
    pullback (deltaOpRev.{u} ≫ cutNerve ≫ assReverse) e ≅
      assocSq cutNerve.{u} (e ≫ assReverse) where
  hom := pullback.lift (pullback.fst _ _ ≫ deltaOpRev) (pullback.snd _ _) (by
    have h := congrArg (· ≫ assReverse.{u})
      (pullback.condition (f := deltaOpRev.{u} ≫ cutNerve ≫ assReverse) (g := e))
    simp only [Category.assoc, assReverse_comp_self, Category.comp_id] at h
    simpa only [Category.assoc] using h)
  inv := pullback.lift (pullback.fst _ _ ≫ deltaOpRev) (pullback.snd _ _) (by
    have h := congrArg (· ≫ assReverse.{u})
      (pullback.condition (f := cutNerve.{u}) (g := e ≫ assReverse))
    simp only [Category.assoc, assReverse_comp_self, Category.comp_id] at h
    simpa only [Category.assoc, reassoc_of% deltaOpRev_comp_self] using h)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        deltaOpRev_comp_self, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        deltaOpRev_comp_self, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]

/-- `endOneRevIso` is `rev` on `N(Δ)ᵒᵖ`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
@[reassoc]
theorem endOneRevIso_hom_fst (e : E ⟶ assNerve.{u}) :
    (endOneRevIso e).hom ≫ pullback.fst cutNerve.{u} (e ≫ assReverse) =
      pullback.fst _ _ ≫ deltaOpRev :=
  pullback.lift_fst _ _ _

/-- `endOneRevIso` is the identity on `E`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
@[reassoc]
theorem endOneRevIso_hom_snd (e : E ⟶ assNerve.{u}) :
    (endOneRevIso e).hom ≫ pullback.snd cutNerve.{u} (e ≫ assReverse) = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- No hypothesis on `e`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def xEndOneIso (e : E ⟶ assNerve.{u}) :
    pullback (lift (𝟙 deltaOpNerve.{u}) (const (stdSimplex.obj₀Equiv.symm 1)))
        (pullback.fst rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) ≅
      assocSq cutNerve.{u} (e ≫ assReverse) :=
  pullbackRightPullbackFstIso _ _ _ ≪≫ pullbackRightPullbackFstIso _ _ _ ≪≫
    pullback.congrHom (by rw [Category.assoc]; exact rmSqMap_end_one) rfl ≪≫ endOneRevIso e

/-- `xEndOneIso` lies over `rev : N(Δ)ᵒᵖ → N(Δ)ᵒᵖ`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem xEndOneIso_hom_fst (e : E ⟶ assNerve.{u}) :
    (xEndOneIso e).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ deltaOpRev := by
  simp only [xEndOneIso, Iso.trans_hom, Category.assoc, endOneRevIso_hom_fst,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst_assoc, Category.comp_id,
    pullbackRightPullbackFstIso_hom_fst_assoc]

/-- `xEndOneIso` lies over `E₁⊗`: the map to `E₁⊗` of `X` over `{1}` is that of `Assoc²`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem xEndOneIso_hom_snd (e : E ⟶ assNerve.{u}) :
    (xEndOneIso e).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _ := by
  simp only [xEndOneIso, Iso.trans_hom, Category.assoc, endOneRevIso_hom_snd,
    pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id,
    pullbackRightPullbackFstIso_hom_snd, pullbackRightPullbackFstIso_hom_snd_assoc]

/-- The square of `LM² ×_{Δ¹} {1}`: for maps `a` to `N(Δ)ᵒᵖ` and `b` to `LM²` over the end `{1}`,
`b ≫ (LM² → E₁⊗)` and `a ≫ rev` satisfy the square of `Assoc²` formed with `e ≫ σ`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmSqTied.endOne_square (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex})
    {Y : SSet.{u}} (a : Y ⟶ deltaOpNerve.{u}) (b : Y ⟶ lmSqTied e x)
    (hab : a ≫ lift (𝟙 deltaOpNerve.{u}) (const (stdSimplex.obj₀Equiv.symm 1)) =
      b ≫ lmSq.proj rmSqMap EkModule.rmToAss e x) :
    (a ≫ deltaOpRev) ≫ cutNerve = (b ≫ lmSqTied.toE e x) ≫ e ≫ assReverse := by
  have h1 := lmSqTied.toE_comp e x
  have h2 := rmSqMap_end_one.{u}
  symm
  calc (b ≫ lmSqTied.toE e x) ≫ e ≫ assReverse
      = b ≫ (lmSqTied.toE e x ≫ e) ≫ assReverse := by simp only [Category.assoc]
    _ = (b ≫ lmSq.proj rmSqMap EkModule.rmToAss e x) ≫ rmSqMap ≫ EkModule.rmToAss ≫ assReverse := by
      rw [h1]; simp only [Category.assoc]
    _ = a ≫ (lift (𝟙 deltaOpNerve.{u}) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ rmSqMap ≫
        EkModule.rmToAss) ≫ assReverse := by rw [← hab]; simp only [Category.assoc]
    _ = (a ≫ deltaOpRev) ≫ cutNerve := by
      rw [h2]; simp only [Category.assoc, assReverse_comp_self, Category.comp_id]

/-- The map `LM² ×_{Δ¹} {1} → Assoc²` (with `e ≫ σ`), `(τ, s) ↦ (rev τ, s ↦ E₁⊗)`, through which
`LM² ×_{Δ¹} {1} → E₁⊗` factors: the end `{1}`, as a map of simplicial sets
over `rev : N(Δ)ᵒᵖ → N(Δ)ᵒᵖ` and over `E₁⊗`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def lmSqEndOneToAssocSq (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex}) :
    pullback (lift (𝟙 deltaOpNerve.{u}) (const (stdSimplex.obj₀Equiv.symm 1)))
        (lmSq.proj rmSqMap EkModule.rmToAss e x) ⟶ assocSq cutNerve.{u} (e ≫ assReverse) :=
  pullback.lift (pullback.fst _ _ ≫ deltaOpRev) (pullback.snd _ _ ≫ lmSqTied.toE e x)
    (lmSqTied.endOne_square e x _ _ pullback.condition)

/-- `LM² ×_{Δ¹} {1} → E₁⊗` is `LM² ×_{Δ¹} {1} → Assoc² → E₁⊗`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmSqEndOneToAssocSq_snd (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex}) :
    lmSqEndOneToAssocSq e x ≫ pullback.snd _ _ = pullback.snd _ _ ≫ lmSqTied.toE e x :=
  pullback.lift_snd _ _ _

/-- `LM² ×_{Δ¹} {1} → Assoc²` lies over `rev : N(Δ)ᵒᵖ → N(Δ)ᵒᵖ`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmSqEndOneToAssocSq_fst (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex}) :
    lmSqEndOneToAssocSq e x ≫ pullback.fst _ _ = pullback.fst _ _ ≫ deltaOpRev :=
  pullback.lift_fst _ _ _

end EndOne

/-- A coCartesian edge of `p : X ⟶ Y` in `SSet.{0}` stays coCartesian for `uliftFunctor.map p` in
`SSet.{u}`, at every universe `u` (horns and simplices carried across universes).

See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_uliftMap_univ {X Y : SSet.{0}} (p : X ⟶ Y) (e : X _⦋1⦌)
    (he : IsCocartesianEdge p e) :
    IsCocartesianEdge (uliftFunctor.{u}.map p) (ULift.up e) := by
  intro n σ τ hσ sq
  let up : ∀ k, (Δ[n + 2] : SSet.{0}).obj k → (Δ[n + 2] : SSet.{u}).obj k :=
    fun _ s => stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv.{0} s)
  let dn : ∀ k, (Δ[n + 2] : SSet.{u}).obj k → (Δ[n + 2] : SSet.{0}).obj k :=
    fun _ s => stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{u} s)
  let hu : ∀ k, (Λ[n + 2, 0] : SSet.{0}).obj k → (Λ[n + 2, 0] : SSet.{u}).obj k :=
    fun k s => ⟨up k s.1, s.2⟩
  let σ' : (Λ[n + 2, 0] : SSet.{0}) ⟶ X :=
    { app k := TypeCat.ofHom fun s => ULift.down (σ.app k (hu k s))
      naturality k k' g := by
        ext s
        exact congrArg ULift.down (ConcreteCategory.congr_hom (σ.naturality g) (hu k s)) }
  let τ' : (Δ[n + 2] : SSet.{0}) ⟶ Y :=
    { app k := TypeCat.ofHom fun s => ULift.down (τ.app k (up k s))
      naturality k k' g := by
        ext s
        exact congrArg ULift.down (ConcreteCategory.congr_hom (τ.naturality g) (up k s)) }
  have sq' : CommSq σ' Λ[n + 2, 0].ι p τ' := ⟨by
    ext k s
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w k) (hu k s))⟩
  obtain ⟨⟨l⟩⟩ := he n σ' τ' (by exact congrArg ULift.down hσ) sq'
  let L : (Δ[n + 2] : SSet.{u}) ⟶ uliftFunctor.{u}.obj X :=
    { app k := TypeCat.ofHom fun s => ULift.up (l.l.app k (dn k s))
      naturality k k' g := by
        ext s
        exact congrArg ULift.up (ConcreteCategory.congr_hom (l.l.naturality g) (dn k s)) }
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk L ?_ ?_)
  · ext k s
    exact congrArg ULift.up
      (ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left k) ⟨dn k s.1, s.2⟩)
  · ext k s
    exact congrArg ULift.up
      (ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_right k) (dn k s))

namespace LMCocartesian

/-- At every universe `u`: the edge of `N(LM⊗)` of a map of `LM⊗` over an inert map of `Fin∗` is
`N(LM⊗) → N(Fin∗)`-coCartesian.

See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_lmEdge_univ {x y : LM} (f : x ⟶ y)
    (hf : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f)) :
    IsCocartesianEdge lmProj.{u} (ULift.up (ComposableArrows.mk₁ f)) := by
  have h := isCocartesianEdge_uliftMap_univ.{u} _ _
    (isCocartesianEdge_nerveMap _ f (isStronglyCocartesian_of_inert f hf))
  exact h

/-- At every universe `u`: every edge of `N(LM⊗)` over an inert map of `Fin∗` is coCartesian.

See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_lmProj_univ (e : lmNerve.{u} _⦋1⦌)
    (he : FinPointed.inert (lmProj.{u}.app _ e).down.hom) :
    IsCocartesianEdge lmProj.{u} e := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_lmEdge_univ f he

/-- At every universe `u`: an edge of `N(LM⊗)` is inert exactly when its image in `Fin∗` is inert.

See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isInertOver_lmProj_iff_univ (e : lmNerve.{u} _⦋1⦌) :
    IsInertOver lmProj.{u} e ↔ FinPointed.inert (lmProj.{u}.app _ e).down.hom :=
  ⟨fun h => h.1, fun h => ⟨h, isCocartesianEdge_lmProj_univ e h⟩⟩

end LMCocartesian

namespace RMCocartesian

open SSet.LMCocartesian

/-- At every universe `u`: the edge of `N(RM⊗)` of a map of `RM⊗` over an inert map of `Fin∗` is
`N(RM⊗) → N(Fin∗)`-coCartesian.

See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_rmEdge_univ {x y : RM} (f : x ⟶ y)
    (hf : FinPointed.inert ((RM.toAss ⋙ Ass.toFinPointed).map f)) :
    IsCocartesianEdge rmProj.{u} (ULift.up (ComposableArrows.mk₁ f)) := by
  have h := isCocartesianEdge_uliftMap_univ.{u} _ _
    (isCocartesianEdge_nerveMap _ f (RMCocartesian.isStronglyCocartesian_of_inert f hf))
  exact h

/-- At every universe `u`: every edge of `N(RM⊗)` over an inert map of `Fin∗` is coCartesian.

See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_rmProj_univ (e : rmNerve.{u} _⦋1⦌)
    (he : FinPointed.inert (rmProj.{u}.app _ e).down.hom) :
    IsCocartesianEdge rmProj.{u} e := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_rmEdge_univ f he

/-- At every universe `u`: an edge of `N(RM⊗)` is inert exactly when its image in `Fin∗` is inert.

See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isInertOver_rmProj_iff_univ (e : rmNerve.{u} _⦋1⦌) :
    IsInertOver rmProj.{u} e ↔ FinPointed.inert (rmProj.{u}.app _ e).down.hom :=
  ⟨fun h => h.1, fun h => ⟨h, isCocartesianEdge_rmProj_univ e h⟩⟩

end RMCocartesian

end SSet
