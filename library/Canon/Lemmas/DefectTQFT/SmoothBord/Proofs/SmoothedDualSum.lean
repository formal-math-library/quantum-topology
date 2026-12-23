/-
Decorated duals of disjoint unions of smoothed triangulations.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.DualSum
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothedSum

/-!
# Decorated duals of disjoint unions

The dual of the disjoint union of two triangulations with smoothed coordinates is the disjoint union
of the duals.

## Main definition

* `DefectTQFT.SmoothedTriangulation.dualSum`: the isomorphism for closed manifolds.

## Main result

* `DefectTQFT.SmoothedBordism.exists_sum`: the dual of a disjoint union of bordisms.
-/

open CategoryTheory MonoidalCategory OrientedStratified Function
open scoped Manifold ContDiff

noncomputable section

universe u

namespace DefectTQFT

variable {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L} {X Y X' Y' P : BordismB.ClosedOrientedManifold m}

theorem SmoothedTriangulation.isIso_dual_sum (s : SmoothedTriangulation X)
    (t : SmoothedTriangulation Y) (hA : A.HasDualModels F) :
    DecoratedClosed.IsIso ((s.dual hA).sum (t.dual hA)) ((s.sum t).dual hA)
      (Homeomorph.refl (X.carrier ⊕ Y.carrier)) :=
  isIso_sum_closedDual hA _ _ _ (.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    (fun x => keepsLargest_of_extend strictMono_inlV (s.exists_pos x) (.of_forall fun _ => rfl))
    fun y => keepsLargest_of_extend strictMono_inrV (t.exists_pos y) (.of_forall fun _ => rfl)

/-- The dual of a disjoint union is the disjoint union of the duals. -/
def SmoothedTriangulation.dualSum (s : SmoothedTriangulation X) (t : SmoothedTriangulation Y)
    (hA : A.HasDualModels F) : s.dual hA ⊗ t.dual hA ≅ (s.sum t).dual hA :=
  DecoratedClosed.homeoIso _ (s.isIso_dual_sum t hA)

variable {W : BordismB X Y} {W' : BordismB X' Y'} {s : SmoothedTriangulation X}
  {t : SmoothedTriangulation Y} {s' : SmoothedTriangulation X'} {t' : SmoothedTriangulation Y'}

/-- Functions extended by zero to more vertices, which are then renumbered. -/
private theorem keepsLargest_of_renumber {M N : Type*} [TopologicalSpace M] {a b c : ℕ}
    {l : M → Fin a → ℝ} {l' : N → Fin c → ℝ} {f : M → N} {j : Fin a → Fin b} (hj : StrictMono j)
    (σ : Fin b ≃ Fin c) (hσ : StrictMono fun v => σ (j v)) (hpos : ∀ x, ∃ v, 0 < l x v)
    (h : ∀ y, l' (f y) = extend j (l y) 0 ∘ σ.symm) (x : M) : KeepsLargest l l' f x :=
  keepsLargest_of_extend hσ (hpos x) (.of_forall fun y => (h y).trans
    (extend_comp_symm (e := .refl _) hj.injective hσ.injective (fun _ => rfl) _))

/-- **The dual of a disjoint union of bordisms.** The disjoint union of two smoothed triangulations
with full ends, with renumbered vertices and with another parametrisation of the outgoing end, has
as dual the disjoint union of the duals. -/
theorem SmoothedBordism.exists_sum (hA : A.HasDualModels F) {u : SmoothedBordism W s t}
    {u' : SmoothedBordism W' s' t'} (hu : u.toBordismTriangulation.IsFull)
    (hu' : u'.toBordismTriangulation.IsFull) {V : BordismB (X.sum X') P}
    {r : SmoothedTriangulation P}
    (Φ : (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier)
    (hΦ : (W.sum W').orientation.Preserves V.orientation Φ)
    (g : (Y.sum Y').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : (Y.sum Y').orientation.Preserves P.orientation g)
    (hin : ∀ p, Φ ((W.sum W').inCollar p) = V.inCollar p)
    (hout : ∀ p, Φ ((W.sum W').outCollar p) = V.outCollar (p.1, g p.2))
    {φ : P.carrier → (Y.sum Y').carrier}
    (E : EndIso r.toTriangulation (t.sum t').toTriangulation φ) (hφ : ∀ x, g.symm x = φ x)
    (hE : ∀ x v, r.coord x v = (t.sum t').coord (φ x) (E.e v)) {n : ℕ}
    (σ : Fin (u.toTriangulation.sum u'.toTriangulation).numVertices ≃ Fin n)
    (hσ₀ : StrictMono fun v => σ (sumMap u.inVertex u'.inVertex v))
    (hσ₁ : StrictMono fun v => σ (sumMap u.outVertex u'.outVertex (E.e v)))
    (hl : StrictMono fun v => σ (inlV v)) (hr : StrictMono fun v => σ (inrV v)) :
    ∃ (h : DecoratedClosed.IsIso ((t.dual hA).sum (t'.dual hA)) (r.dual hA) g.toHomeomorph)
      (v : SmoothedBordism V (s.sum s') r), v.toBordismTriangulation.IsFull ∧
      (v.dual hA).toHom = (s.dualSum s' hA).inv ≫ ((u.dual hA).toHom ⊗ₘ (u'.dual hA).toHom) ≫
        DecoratedClosed.homeoHom (N := r.dual hA) g.toHomeomorph h := by
  obtain rfl : g.symm = φ := funext hφ
  have hr' (x : (Y.sum Y').carrier) : r.coord (g x) = (t.sum t').coord x ∘ E.e :=
    funext fun v => (hE _ v).trans (by rw [g.symm_apply_apply]; rfl)
  have he (w) := congrArg (fun w => σ (sumMap u.outVertex u'.outVertex w)) (E.e.apply_symm_apply w)
  have h1 : StrictMono fun v => E.e.symm (inlV v) := fun a b hab => hσ₁.lt_iff_lt.1 <|
    (he _).trans_lt <| lt_of_lt_of_eq (by
      simpa only [sumMap, sumCasesV_inlV] using hl (u.strictMono_outVertex hab)) (he _).symm
  have h2 : StrictMono fun v => E.e.symm (inrV v) := fun a b hab => hσ₁.lt_iff_lt.1 <|
    (he _).trans_lt <| lt_of_lt_of_eq (by
      simpa only [sumMap, sumCasesV_inrV] using hr (u'.strictMono_outVertex hab)) (he _).symm
  have h := isIso_sum_closedDual hA (t.isTransverseAt _) (t'.isTransverseAt _) (r.isTransverseAt _)
    g hg (keepsLargest_of_renumber strictMono_inlV _ h1 t.exists_pos fun y => hr' (.inl y))
    (keepsLargest_of_renumber strictMono_inrV _ h2 t'.exists_pos fun y => hr' (.inr y))
  let v : SmoothedBordism V (s.sum s') r := .sum hu hu' Φ hin (fun p => (hout _).trans
    (by rw [g.apply_symm_apply])) E hE σ hσ₀ hσ₁
  have hv (q : (W.sum W').carrier) : v.coord (Φ q) = sumCoord u.coord u'.coord q ∘ σ.symm :=
    congrArg (sumCoord u.coord u'.coord · ∘ σ.symm) (Φ.symm_apply_apply q)
  refine ⟨h, v, FullEndsTriangulation.isFull_toBordismTriangulation _, Eq.symm ?_⟩
  exact (Iso.inv_comp_eq _).2 (u.isTransverseFamily.sum_dual_comp_homeoHom hA _ _ _ _ _ _
    u'.isTransverseFamily v.isTransverseFamily (s.isIso_dual_sum s' hA) h Φ hΦ
    (keepsLargest_of_renumber strictMono_inlV σ hl u.exists_pos fun y => hv (.inl y))
    (keepsLargest_of_renumber strictMono_inrV σ hr u'.exists_pos fun y => hv (.inr y)) hin hout)

end DefectTQFT

end
