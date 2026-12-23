/-
Orthonormal bases of fusion-tree states.
-/
import Canon.Anyon.LineProtocol
import Canon.Lemmas.Anyon.CodeSpace
import Canon.Lemmas.Anyon.FusionTree
import Canon.Lemmas.TensorCat.CStar.Decomposition

/-!
# The states of a fusion tree form an orthonormal basis

For a simple charge `x` the states of `k` anyons with a simple total charge `t` have an
orthonormal basis of fusion-tree states, of the tree that fuses each anyon with the charge of
those after it.

## Main results

* `Anyon.intervalProj_succ`: the projection of an interval of the last `k` of `k + 1` anyons.
* `Anyon.HasFusionTree.cons`: a tree of the last `k` anyons stays one after an anyon is put
  before them.
* `Anyon.exists_orthonormal_fusionTreeState`: the orthonormal basis.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A line of `i + 1 + n` anyons is one anyon beside a line of `i + n`. -/
theorem chargeTensor_replicate_succ (x : C) (i n : ℕ) :
    chargeTensor (List.replicate (i + 1 + n) x) = x ⊗ chargeTensor (List.replicate (i + n) x) :=
  congrArg (fun N => chargeTensor (List.replicate N x)) (Nat.add_right_comm i 1 n)

/-- A line split after its first `i + 1` anyons is its first anyon beside the line of the others
split after `i`. -/
theorem lineSplit_succ (x : C) (i n : ℕ) :
    (lineSplit x (i + 1) n).hom =
      (eqToHom (chargeTensor_replicate_succ x i n) ≫ x ◁ (lineSplit x i n).hom ≫
          (α_ x (chargeTensor (List.replicate i x)) (chargeTensor (List.replicate n x))).inv :) := by
  have h : ∀ (L : List C) (e : List.replicate i x ++ List.replicate n x = L)
      (e₁ : chargeTensor (List.replicate (i + 1 + n) x) =
        x ⊗ chargeTensor (List.replicate i x ++ List.replicate n x))
      (e₂ : chargeTensor (List.replicate (i + 1 + n) x) = x ⊗ chargeTensor L)
      (A : chargeTensor (List.replicate i x ++ List.replicate n x) ⟶
        chargeTensor (List.replicate i x) ⊗ chargeTensor (List.replicate n x)),
      eqToHom e₁ ≫ x ◁ A ≫ (α_ _ _ _).inv =
        eqToHom e₂ ≫ x ◁ (eqToHom (congrArg chargeTensor e.symm) ≫ A) ≫ (α_ _ _ _).inv := by
    intro L e e₁ e₂ A
    subst e
    simp
  exact h _ (List.replicate_add i n x).symm (congrArg chargeTensor (List.replicate_add (i + 1) n x))
    (chargeTensor_replicate_succ x i n)
    (appendIso (List.replicate i x) (List.replicate n x)).hom

/-- The inverse of the split after the first `i + 1` anyons. -/
theorem lineSplit_succ_inv (x : C) (i n : ℕ) :
    (lineSplit x (i + 1) n).inv =
      ((α_ x (chargeTensor (List.replicate i x)) (chargeTensor (List.replicate n x))).hom ≫
        x ◁ (lineSplit x i n).inv ≫ eqToHom (chargeTensor_replicate_succ x i n).symm :) := by
  refine Iso.inv_ext ?_
  rw [lineSplit_succ]
  change (eqToHom (chargeTensor_replicate_succ x i n) ≫ x ◁ (lineSplit x i n).hom ≫
    (α_ _ _ _).inv) ≫ (α_ _ _ _).hom ≫ x ◁ (lineSplit x i n).inv ≫ eqToHom _ = 𝟙 _
  simp

end Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The projection of an interval that does not meet the first anyon is the projection of the
interval on the line of the other anyons, beside it. -/
theorem intervalProj_succ (x : C) (c : SimpleClass C) (i j l : ℕ) :
    intervalProj x c (i + 1) j l =
      eqToHom (chargeTensor_replicate_succ x i (j + l)) ≫ x ◁ intervalProj x c i j l ≫
        eqToHom (chargeTensor_replicate_succ x i (j + l)).symm := by
  simp only [intervalProj, lineSplit_succ, lineSplit_succ_inv]
  generalize (lineSplit x j l).hom ≫ _ = P
  change (eqToHom (chargeTensor_replicate_succ x i (j + l)) ≫ x ◁ (lineSplit x i (j + l)).hom ≫
    (α_ _ _ _).inv) ≫ (x ⊗ chargeTensor (List.replicate i x)) ◁ P ≫ (α_ _ _ _).hom ≫
      x ◁ (lineSplit x i (j + l)).inv ≫ eqToHom (chargeTensor_replicate_succ x i (j + l)).symm = _
  simp

/-- An anyon put before the others keeps their definite charges. -/
theorem HasDefiniteCharge.cons {x : C} {k : ℕ} {a t : C}
    {v : a ⟶ chargeTensor (List.replicate k x)} (u : t ⟶ x ⊗ a) {i j : ℕ}
    (h : HasDefiniteCharge x v i j) :
    HasDefiniteCharge x (k := k + 1) (u ≫ x ◁ v) (i + 1) j := by
  obtain ⟨l, hl, c, hc⟩ := h
  subst hl
  refine ⟨l, by omega, c, ?_⟩
  replace hc : v ≫ intervalProj x c i j l = v :=
    ((congrArg (v ≫ ·) (Category.id_comp _)).symm.trans hc).trans (Category.comp_id _)
  rw [intervalProj_succ]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← whiskerLeft_comp_assoc, hc]
  rfl

/-- An anyon put before the others keeps their fusion trees. -/
theorem HasFusionTree.cons {x : C} {k : ℕ} {a t : C}
    {v : a ⟶ chargeTensor (List.replicate k x)} (u : t ⟶ x ⊗ a) {i j : ℕ}
    (h : HasFusionTree x v i j) :
    HasFusionTree x (k := k + 1) (u ≫ x ◁ v) (i + 1) j := by
  induction h with
  | leaf h => exact .leaf (h.cons u)
  | @node i j l hl hr h ihl ihr =>
    rw [Nat.add_right_comm] at ihr
    exact .node ihl ihr (h.cons u)

/-- The states of `k` anyons of a simple charge with any simple total charge have a finite
orthonormal spanning family with fusion trees. -/
theorem exists_orthonormal_hasFusionTree (x : C) [Simple x] :
    ∀ (k : ℕ) (t : C) [Simple t],
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (v : ι → (t ⟶ chargeTensor (List.replicate k x))),
        (∀ a b, v a ≫ dagger (v b) = if a = b then 𝟙 t else 0) ∧
        (∀ f : t ⟶ chargeTensor (List.replicate k x), ∑ a, (f ≫ dagger (v a)) ≫ v a = f) ∧
        ∀ a, k = 0 ∨ HasFusionTree x (v a) 0 k
  | 0, t, _ => by
    obtain ⟨v, h₁, h₂, -⟩ := exists_orthonormal_hom t (chargeTensor (List.replicate 0 x))
    exact ⟨_, inferInstance, inferInstance, v, h₁, h₂, fun _ => Or.inl rfl⟩
  | k + 1, t, ht => by
    classical
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    choose ι hι _hι v hv₁ hv₂ hv₃ using fun a : SimpleClass C =>
      exists_orthonormal_hasFusionTree x k a.out
    -- reindex by initial segments, to decompose the line of the last `k` anyons
    let w : ∀ a : SimpleClass C, Fin (Fintype.card (ι a)) →
        (a.out ⟶ chargeTensor (List.replicate k x)) :=
      fun a => v a ∘ (Fintype.equivFin (ι a)).symm
    obtain ⟨d, hd⟩ := exists_isometricDecomposition_of_orthonormal
      (chargeTensor (List.replicate k x)) w
      (fun a p q => by simp [w, hv₁])
      (fun a f => ((Fintype.equivFin (ι a)).symm.sum_comp
        fun b => (f ≫ dagger (v a b)) ≫ v a b).trans (hv₂ a f))
    choose u hu₁ hu₂ _ using fun p : d.J => exists_orthonormal_hom t (x ⊗ (d.cls p).out)
    refine ⟨(Σ p : d.J, Fin (Module.finrank ℂ (t ⟶ x ⊗ (d.cls p).out))), inferInstance,
      inferInstance, fun pq => u pq.1 pq.2 ≫ x ◁ d.v pq.1, ?_, ?_, ?_⟩
    on_goal 2 => change ∀ f : t ⟶ x ⊗ chargeTensor (List.replicate k x),
      ∑ pq : (Σ p : d.J, Fin (Module.finrank ℂ (t ⟶ x ⊗ (d.cls p).out))),
        (f ≫ dagger (u pq.1 pq.2 ≫ x ◁ d.v pq.1)) ≫ u pq.1 pq.2 ≫ x ◁ d.v pq.1 = f
    · rintro ⟨p, a⟩ ⟨q, b⟩
      change (u p a ≫ x ◁ d.v p) ≫ dagger (X := t) (Y := x ⊗ _) (u q b ≫ x ◁ d.v q) = _
      rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft]
      simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      by_cases hpq : p = q
      · subst hpq
        rw [d.comp_dagger_self, MonoidalCategory.whiskerLeft_id, Category.id_comp, hu₁]
        simp
      · rw [d.comp_dagger_of_ne _ _ hpq, MonoidalPreadditive.whiskerLeft_zero,
          Limits.zero_comp, Limits.comp_zero, if_neg fun h => hpq (congrArg Sigma.fst h)]
    · intro f
      calc _ = ∑ p, (∑ a, ((f ≫ x ◁ dagger (d.v p)) ≫ dagger (u p a)) ≫ u p a) ≫ x ◁ d.v p := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun a _ => ?_
            change (f ≫ dagger (X := t) (Y := x ⊗ _) (u p a ≫ x ◁ d.v p)) ≫ u p a ≫ x ◁ d.v p = _
            rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft]
            exact (by simp [Category.assoc])
        _ = ∑ p, f ≫ x ◁ (dagger (d.v p) ≫ d.v p) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hu₂, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        _ = f := by
            rw [← Preadditive.comp_sum, ← whiskerLeft_sum, d.sum_dagger_comp,
              MonoidalCategory.whiskerLeft_id]
            exact Category.comp_id f
    · rintro ⟨p, a⟩
      refine Or.inr ?_
      have first : HasFusionTree x (k := k + 1) (u p a ≫ x ◁ d.v p) 0 1 :=
        .leaf (hasDefiniteCharge_one x _ k.succ_pos)
      obtain ⟨b, hb⟩ := hd p
      rcases hv₃ (d.cls p) ((Fintype.equivFin (ι (d.cls p))).symm b) with hk | hk
      · subst hk
        exact first
      · have hk' : HasFusionTree x (k := k + 1) (u p a ≫ x ◁ d.v p) 1 k := by
          rw [hb]
          exact hk.cons (u p a)
        exact (congrArg (HasFusionTree x (k := k + 1) (u p a ≫ x ◁ d.v p) 0)
          (Nat.add_comm 1 k)).mp (.node first hk'
            ((congrArg (HasDefiniteCharge x (k := k + 1) (u p a ≫ x ◁ d.v p) 0)
              (Nat.add_comm k 1)).mp (hasDefiniteCharge_all x _)))

/-- **Fusion-tree states form orthonormal bases**: the states of `k` anyons of a simple charge `x`
with simple total charge `t` have an orthonormal basis of fusion-tree states. -/
theorem exists_orthonormal_fusionTreeState (x t : C) [Simple x] [Simple t] (k : ℕ) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ (t ⟶ chargeTensor (List.replicate k x)))) ℂ
        (t ⟶ chargeTensor (List.replicate k x)),
      (∀ i, IsFusionTreeState x (b i)) ∧
        ∀ i j, b i ≫ dagger (b j) = if i = j then 𝟙 t else 0 := by
  obtain ⟨ι, _, _, v, h₁, h₂, h₃⟩ := exists_orthonormal_hasFusionTree x k t
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun f => f ≫ dagger (v i)) hg
    simp only [Preadditive.sum_comp, Linear.smul_comp, h₁, Limits.zero_comp] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj, smul_zero])
      (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl] at h
    exact (smul_eq_zero.1 h).resolve_right (id_nonzero t)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := fun f _ => by
    rw [← h₂ f]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let b := Module.Basis.mk hli hsp
  let e : ι ≃ Fin (Module.finrank ℂ (t ⟶ chargeTensor (List.replicate k x))) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex e, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · simp only [Module.Basis.reindex_apply, b, Module.Basis.mk_apply]
    exact stateNormSq_eq_of_comp_dagger ((h₁ _ _).trans (by simp))
  · simp only [Module.Basis.reindex_apply, b, Module.Basis.mk_apply]
    exact h₃ _
  · simp [b, h₁]

end Anyon
