/-
The canonical diffeomorphisms of disjoint unions and p₁-structures.
-/
import Canon.Lemmas.Bordism.P1.Monoidal

/-!
# Associativity, symmetry and units of disjoint unions with `p₁`-structure

The canonical diffeomorphisms of disjoint unions are the identity on tangent vectors, so they carry
`p₁`-structures to `p₁`-structures, and disjoint unions of bordisms with `p₁`-structure are
associative, commutative and unital up to relabelling the ends.

## Main results

* `BordismB.P1Surface.preserves_sumCongr`, `preserves_sumAssoc`, `preserves_sumComm`,
  `preserves_sumEmpty`, `preserves_emptySum`: the canonical diffeomorphisms.
* `BordismB.P1Cobordism.sum_assoc_equiv`, `sum_comm_equiv`, `sum_empty_equiv`, `empty_sum_equiv`:
  naturality, on representatives.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

section Differentials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B]
  [TopologicalSpace C] [ChartedSpace H C]

/-- The associativity of disjoint unions is the identity on tangent vectors. -/
theorem mfderiv_sumAssoc_apply (x : (A ⊕ B) ⊕ C) (v : E) :
    (mfderiv I I (Diffeomorph.sumAssoc I A ∞ B C) x : E → E) v = v := by
  rcases x with (x | x) | x
  · have h := (mfderiv_comp_inl (I := I) (I₂ := I)
      (Diffeomorph.sumAssoc I A ∞ B C ∘ Sum.inl) x).trans
      (mfderiv_comp_inl (I := I) (I₂ := I) (Diffeomorph.sumAssoc I A ∞ B C) (Sum.inl x))
    exact (DFunLike.congr_fun h v).symm.trans (mfderiv_inl_apply (I := I) (M' := B ⊕ C) x v)
  · have h := (mfderiv_comp_inr (I := I) (I₂ := I)
      (Diffeomorph.sumAssoc I A ∞ B C ∘ Sum.inl) x).trans
      (mfderiv_comp_inl (I := I) (I₂ := I) (Diffeomorph.sumAssoc I A ∞ B C) (Sum.inr x))
    have h' := mfderiv_inr_comp (I := I) (I₂ := I) (M := A) (Sum.inl : B → B ⊕ C) x
    exact (DFunLike.congr_fun h v).symm.trans ((DFunLike.congr_fun h' v).trans
      (mfderiv_inl_apply (I := I) (M' := C) x v))
  · have h := mfderiv_comp_inr (I := I) (I₂ := I) (Diffeomorph.sumAssoc I A ∞ B C) x
    have h' := mfderiv_inr_comp (I := I) (I₂ := I) (M := A) (Sum.inr : C → B ⊕ C) x
    exact (DFunLike.congr_fun h v).symm.trans ((DFunLike.congr_fun h' v).trans
      (mfderiv_inr_apply (I := I) (M := B) x v))

/-- The exchange of the parts of a disjoint union is the identity on tangent vectors. -/
theorem mfderiv_sumComm_apply (x : A ⊕ B) (v : E) :
    (mfderiv I I (Diffeomorph.sumComm I A ∞ B) x : E → E) v = v := by
  rcases x with x | x
  · exact (DFunLike.congr_fun (mfderiv_comp_inl (I := I) (I₂ := I) (Diffeomorph.sumComm I A ∞ B) x)
      v).symm.trans (mfderiv_inr_apply (I := I) (M := B) x v)
  · exact (DFunLike.congr_fun (mfderiv_comp_inr (I := I) (I₂ := I) (Diffeomorph.sumComm I A ∞ B) x)
      v).symm.trans (mfderiv_inl_apply (I := I) (M' := A) x v)

/-- Dropping an empty part on the right is the identity on tangent vectors. -/
theorem mfderiv_sumEmpty_apply [IsEmpty B] (x : A ⊕ B) (v : E) :
    (mfderiv I I (Diffeomorph.sumEmpty I A ∞ (M' := B)) x : E → E) v = v := by
  rcases x with x | x
  · have h := mfderiv_comp_inl (I := I) (I₂ := I) (Diffeomorph.sumEmpty I A ∞ (M' := B)) x
    refine (DFunLike.congr_fun h v).symm.trans ?_
    change mfderiv I I id x v = v
    rw [mfderiv_id]
    rfl
  · exact isEmptyElim x

/-- Dropping an empty part on the left is the identity on tangent vectors. -/
theorem mfderiv_emptySum_apply [IsEmpty B] (x : B ⊕ A) (v : E) :
    (mfderiv I I (Diffeomorph.emptySum I A B ∞) x : E → E) v = v := by
  rcases x with x | x
  · exact isEmptyElim x
  · have h := mfderiv_comp_inr (I := I) (I₂ := I) (Diffeomorph.emptySum I A B ∞) x
    refine (DFunLike.congr_fun h v).symm.trans ?_
    change mfderiv I I id x v = v
    rw [mfderiv_id]
    rfl

end Differentials

namespace P1Surface

open ClosedOrientedManifold

variable {M N M' N' : P1Surface}

/-- The disjoint union of two diffeomorphisms that carry `p₁`-structures. -/
theorem preserves_sumCongr {f : M.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.manifold.carrier}
    {g : M'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.manifold.carrier} (hf : M.Preserves N f)
    (hg : M'.Preserves N' g) : (M.sum M').Preserves (N.sum N') (sumCongr f g) where
  orientation := ClosedOrientedManifold.preserves_sumCongr hf.orientation hg.orientation
  p1Structure
    | Sum.inl x, u => by
      have h := (mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2) (sumCongr f g) x).symm.trans
        (mfderiv_inl_comp (I := 𝓡 2) (M' := N'.manifold.carrier) f x)
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        N.p1Structure.toFun (f x) (u.1, L u.2)) h).trans (hf.p1Structure x u)
    | Sum.inr x, u => by
      have h := (mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2) (sumCongr f g) x).symm.trans
        (mfderiv_inr_comp (I := 𝓡 2) (M := N.manifold.carrier) g x)
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        N'.p1Structure.toFun (g x) (u.1, L u.2)) h).trans (hg.p1Structure x u)

/-- The associativity diffeomorphism of disjoint unions carries the `p₁`-structure. -/
theorem preserves_sumAssoc (M M' M'' : P1Surface) : ((M.sum M').sum M'').Preserves
    (M.sum (M'.sum M'')) (sumAssoc M.manifold M'.manifold M''.manifold) where
  orientation := ClosedOrientedManifold.preserves_sumAssoc _ _ _
  p1Structure y u := by
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (M.sum (M'.sum M'')).p1Structure.toFun
      (sumAssoc M.manifold M'.manifold M''.manifold y) (u.1, v))
        (mfderiv_sumAssoc_apply (I := 𝓡 2) y u.2)).trans ?_
    rcases y with (y | y) | y <;> rfl

/-- The exchange of the parts of a disjoint union carries the `p₁`-structure. -/
theorem preserves_sumComm (M M' : P1Surface) :
    (M.sum M').Preserves (M'.sum M) (sumComm M.manifold M'.manifold) where
  orientation := ClosedOrientedManifold.preserves_sumComm _ _
  p1Structure y u := by
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (M'.sum M).p1Structure.toFun
      (sumComm M.manifold M'.manifold y) (u.1, v))
        (mfderiv_sumComm_apply (I := 𝓡 2) y u.2)).trans ?_
    rcases y with y | y <;> rfl

/-- The right unit diffeomorphism carries the `p₁`-structure. -/
theorem preserves_sumEmpty (M : P1Surface) :
    (M.sum empty).Preserves M (sumEmpty M.manifold) where
  orientation := ClosedOrientedManifold.preserves_sumEmpty _
  p1Structure y u := by
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => M.p1Structure.toFun
      (sumEmpty M.manifold y) (u.1, v)) (mfderiv_sumEmpty_apply (I := 𝓡 2) y u.2)).trans ?_
    rcases y with y | y
    · rfl
    · exact isEmptyElim y

/-- The left unit diffeomorphism carries the `p₁`-structure. -/
theorem preserves_emptySum (M : P1Surface) :
    (empty.sum M).Preserves M (emptySum M.manifold) where
  orientation := ClosedOrientedManifold.preserves_emptySum _
  p1Structure y u := by
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => M.p1Structure.toFun
      (emptySum M.manifold y) (u.1, v)) (mfderiv_emptySum_apply (I := 𝓡 2) y u.2)).trans ?_
    rcases y with y | y
    · exact isEmptyElim y
    · rfl

end P1Surface

namespace P1Cobordism

open ClosedOrientedManifold

variable {M N M' N' M'' N'' : P1Surface}

/-- Relabelling the outgoing ends commutes with disjoint unions. -/
theorem relabelOut_sum_equiv {P P' : P1Surface} (W : P1Cobordism M N) (W' : P1Cobordism M' N')
    (g : N.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.manifold.carrier) (hg : N.Preserves P g)
    (g' : N'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P'.manifold.carrier) (hg' : N'.Preserves P' g') :
    ((W.relabelOut g hg).sum (W'.relabelOut g' hg')).Equiv
      ((W.sum W').relabelOut (N' := P.sum P') (sumCongr g g')
        (P1Surface.preserves_sumCongr hg hg')) := by
  refine Equiv.of_forall (Diffeomorph.refl _ _ _) (Orientation.Preserves.id _) (fun p => rfl) ?_
    fun x u => ?_
  · rintro ⟨t, y | y⟩ <;> rfl
  · change _ = (W.sum W').p1Structure.toFun x (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) id x u.2)
    rw [mfderiv_id]
    rfl

/-- Naturality of the associativity of disjoint unions, on representatives. -/
theorem sum_assoc_equiv (W : P1Cobordism M N) (W' : P1Cobordism M' N') (W'' : P1Cobordism M'' N'') :
    (((W.sum W').sum W'').relabelOut (N' := N.sum (N'.sum N''))
      (sumAssoc N.manifold N'.manifold N''.manifold) (P1Surface.preserves_sumAssoc N N' N'')).Equiv
      ((W.sum (W'.sum W'')).relabelIn (sumAssoc M.manifold M'.manifold M''.manifold)
        (P1Surface.preserves_sumAssoc M M' M'')) := by
  refine Equiv.of_forall
    (Diffeomorph.sumAssoc (𝓡∂ 3) W.bordism.carrier ∞ W'.bordism.carrier W''.bordism.carrier)
    (Orientation.preserves_sumAssoc _ _ _) ?_ ?_ fun x u => ?_
  · rintro ⟨t, (x | x) | x⟩ <;> rfl
  · rintro ⟨t, y | y | y⟩ <;> rfl
  · refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
      (W.sum (W'.sum W'')).p1Structure.toFun (Diffeomorph.sumAssoc (𝓡∂ 3) W.bordism.carrier ∞
        W'.bordism.carrier W''.bordism.carrier x) (u.1, v))
        (mfderiv_sumAssoc_apply (I := 𝓡∂ 3) x u.2)).symm
    rcases x with (x | x) | x <;> rfl

/-- Naturality of the symmetry of disjoint unions, on representatives. -/
theorem sum_comm_equiv (W : P1Cobordism M N) (W' : P1Cobordism M' N') :
    ((W.sum W').relabelOut (N' := N'.sum N) (sumComm N.manifold N'.manifold)
      (P1Surface.preserves_sumComm N N')).Equiv
      ((W'.sum W).relabelIn (sumComm M.manifold M'.manifold)
        (P1Surface.preserves_sumComm M M')) := by
  refine Equiv.of_forall (Diffeomorph.sumComm (𝓡∂ 3) W.bordism.carrier ∞ W'.bordism.carrier)
    (Orientation.preserves_sumSwap _ _) ?_ ?_ fun x u => ?_
  · rintro ⟨t, x | x⟩ <;> rfl
  · rintro ⟨t, y | y⟩ <;> rfl
  · refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
      (W'.sum W).p1Structure.toFun (Diffeomorph.sumComm (𝓡∂ 3) W.bordism.carrier ∞
        W'.bordism.carrier x) (u.1, v)) (mfderiv_sumComm_apply (I := 𝓡∂ 3) x u.2)).symm
    rcases x with x | x <;> rfl

/-- Naturality of the right unit of disjoint unions, on representatives. -/
theorem sum_empty_equiv (W : P1Cobordism M N) (E : P1Cobordism P1Surface.empty P1Surface.empty)
    [IsEmpty E.bordism.carrier] :
    ((W.sum E).relabelOut (sumEmpty N.manifold) (P1Surface.preserves_sumEmpty N)).Equiv
      (W.relabelIn (sumEmpty M.manifold) (P1Surface.preserves_sumEmpty M)) := by
  refine Equiv.of_forall (Diffeomorph.sumEmpty (𝓡∂ 3) W.bordism.carrier ∞)
    (Orientation.preserves_sumEmpty _ _) ?_ ?_ fun x u => ?_
  · rintro ⟨t, x | x⟩
    · rfl
    · exact isEmptyElim x
  · rintro ⟨t, y⟩
    rfl
  · refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => W.p1Structure.toFun
      (Diffeomorph.sumEmpty (𝓡∂ 3) W.bordism.carrier ∞ (M' := E.bordism.carrier) x) (u.1, v))
        (mfderiv_sumEmpty_apply (I := 𝓡∂ 3) x u.2)).symm
    rcases x with x | x
    · rfl
    · exact isEmptyElim x

/-- Naturality of the left unit of disjoint unions, on representatives. -/
theorem empty_sum_equiv (W : P1Cobordism M N) (E : P1Cobordism P1Surface.empty P1Surface.empty)
    [IsEmpty E.bordism.carrier] :
    ((E.sum W).relabelOut (emptySum N.manifold) (P1Surface.preserves_emptySum N)).Equiv
      (W.relabelIn (emptySum M.manifold) (P1Surface.preserves_emptySum M)) := by
  refine Equiv.of_forall (Diffeomorph.emptySum (𝓡∂ 3) W.bordism.carrier E.bordism.carrier ∞)
    (Orientation.preserves_emptySum _ _) ?_ ?_ fun x u => ?_
  · rintro ⟨t, x | x⟩
    · exact isEmptyElim x
    · rfl
  · rintro ⟨t, y⟩
    rfl
  · refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => W.p1Structure.toFun
      (Diffeomorph.emptySum (𝓡∂ 3) W.bordism.carrier E.bordism.carrier ∞ x) (u.1, v))
        (mfderiv_emptySum_apply (I := 𝓡∂ 3) x u.2)).symm
    rcases x with x | x
    · exact isEmptyElim x
    · rfl

end P1Cobordism

end BordismB
