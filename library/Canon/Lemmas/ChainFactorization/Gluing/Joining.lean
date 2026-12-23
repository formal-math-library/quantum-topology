/-
Gluing two fields with assembled boundary fields.
-/
import Canon.BlobComplex.Assembles

/-!
# Gluing two fields with assembled boundary fields

If the boundary fields of two fields agree on the seam of a gluing, the fields glue, and the
boundary field of the result is assembled from the two remaining parts.
-/

open Set Topology

noncomputable section

namespace BlobComplex

variable {k : ℕ}

/-- The exchange of the two middle parts of four. -/
def Manifold.shuffle (A B C D : Manifold k) :
    (A.sum B).sum (C.sum D) ≃ₜ (A.sum C).sum (B.sum D) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) fun b => Sum.inr (Sum.inl b))
    (Sum.elim (fun c => Sum.inl (Sum.inr c)) fun d => Sum.inr (Sum.inr d))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) fun c => Sum.inr (Sum.inl c))
    (Sum.elim (fun b => Sum.inl (Sum.inr b)) fun d => Sum.inr (Sum.inr d))
  left_inv x := by rcases x with (x | x) | (x | x) <;> rfl
  right_inv x := by rcases x with (x | x) | (x | x) <;> rfl
  continuous_toFun := continuous_sumElim.2
    ⟨continuous_sumElim.2 ⟨continuous_inl.comp continuous_inl, continuous_inr.comp continuous_inl⟩,
      continuous_sumElim.2
        ⟨continuous_inl.comp continuous_inr, continuous_inr.comp continuous_inr⟩⟩
  continuous_invFun := continuous_sumElim.2
    ⟨continuous_sumElim.2 ⟨continuous_inl.comp continuous_inl, continuous_inr.comp continuous_inl⟩,
      continuous_sumElim.2
        ⟨continuous_inl.comp continuous_inr, continuous_inr.comp continuous_inr⟩⟩

/-- Regrouping three parts. -/
def Manifold.assoc (X Y Z : Manifold k) : (X.sum Y).sum Z ≃ₜ X.sum (Y.sum Z) :=
  Homeomorph.sumAssoc X Y Z

/-- Exchanging two parts. -/
def Manifold.swap (X Y : Manifold k) : X.sum Y ≃ₜ Y.sum X :=
  Homeomorph.sumComm X Y

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields n)

/-- Fields on four parts, regrouped from the right. -/
theorem map_sumAssoc_symm (X Y Z : Manifold k) (x : S.Field X) (y : S.Field Y) (z : S.Field Z) :
    S.map (Manifold.assoc X Y Z).symm
        (S.sumEquiv _ _ (x, S.sumEquiv Y Z (y, z))) =
      S.sumEquiv _ _ (S.sumEquiv X Y (x, y), z) := by
  rw [← S.map_sumAssoc X Y Z x y z]
  show S.map _ (S.map (Manifold.assoc X Y Z) _) = _
  rw [← S.map_trans, Homeomorph.self_trans_symm, S.map_refl]

/-- The exchange of the two middle parts carries the four fields along. -/
theorem assembles_shuffle {A B C D : Manifold k} (a : S.Field A) (b : S.Field B) (c : S.Field C)
    (d : S.Field D) :
    S.Assembles (Manifold.shuffle A B C D)
      (S.sumEquiv (A.sum B) (C.sum D) (S.sumEquiv A B (a, b), S.sumEquiv C D (c, d)))
      (S.sumEquiv (A.sum C) (B.sum D) (S.sumEquiv A C (a, c), S.sumEquiv B D (b, d))) := by
  have h₁ := Assembles.homeo (S := S)
    (Manifold.assoc A B (C.sum D))
    (S.sumEquiv _ _ (S.sumEquiv A B (a, b), S.sumEquiv C D (c, d)))
  rw [show S.map (Manifold.assoc A B (C.sum D)) _ = _ from S.map_sumAssoc A B _ a b _] at h₁
  have h₂ := Assembles.homeo (S := S)
    (Manifold.assoc B C D).symm
    (S.sumEquiv _ _ (b, S.sumEquiv C D (c, d)))
  rw [S.map_sumAssoc_symm] at h₂
  have h₃ := Assembles.homeo (S := S) (Manifold.swap B C)
    (S.sumEquiv B C (b, c))
  rw [show S.map (Manifold.swap B C) _ = _ from S.map_sumComm B C b c] at h₃
  have h₄ := Assembles.homeo (S := S)
    (Manifold.assoc C B D)
    (S.sumEquiv _ _ (S.sumEquiv C B (c, b), d))
  rw [show S.map (Manifold.assoc C B D) _ = _ from S.map_sumAssoc C B D c b d] at h₄
  have h₅ := Assembles.homeo (S := S)
    (Manifold.assoc A C (B.sum D)).symm
    (S.sumEquiv _ _ (a, S.sumEquiv _ _ (c, S.sumEquiv B D (b, d))))
  rw [S.map_sumAssoc_symm] at h₅
  have inner := (h₂.comp (h₃.sumRight d)).comp h₄
  have hid := Assembles.homeo (S := S) (Homeomorph.refl A) a
  rw [S.map_refl] at hid
  refine ((h₁.comp (hid.sum inner)).comp h₅).congr_map fun p => ?_
  rcases p with (p | p) | (p | p) <;> rfl

/-- Boundary fields that agree on the seam are cut open from the field assembled from their
rests. -/
theorem exists_cutOpen_of_assembles {P Q X : Manifold (k + 1)} (g : Gluing (P.sum Q) X)
    {RP RQ : Manifold k} {fP : g.seam.sum RP → P.boundary} {fQ : g.seam.sum RQ → Q.boundary}
    {fR : RP.sum RQ → X.boundary} {y : S.Field g.seam} {rP : S.Field RP} {rQ : S.Field RQ}
    {cP : S.Field P.boundary} {cQ : S.Field Q.boundary} {cX : S.Field X.boundary}
    (HP : S.Assembles fP (S.sumEquiv _ _ (y, rP)) cP)
    (HQ : S.Assembles fQ (S.sumEquiv _ _ (y, rQ)) cQ)
    (HR : S.Assembles fR (S.sumEquiv _ _ (rP, rQ)) cX)
    (hfst : ∀ p, (g.fst p).1 = Sum.inl (fP (Sum.inl p)).1)
    (hsnd : ∀ p, (g.snd p).1 = Sum.inr (fQ (Sum.inl p)).1)
    (hR : ∀ r, (fR r).1 = g.proj (Sum.map (fun q => (fP (Sum.inr q)).1)
      (fun q => (fQ (Sum.inr q)).1) r)) :
    ∃ (R : Manifold k) (h : GluingSequence ((g.seam.sum g.seam).sum R) (P.sum Q).boundary)
      (h' : GluingSequence R X.boundary),
      (∀ p, h.proj (Sum.inl p) = g.seams p) ∧
        (∀ r, (h'.proj r).1 = g.proj (h.proj (Sum.inr r)).1) ∧
          ∃ a r, S.glueAlong h (S.sumEquiv _ R (S.sumEquiv g.seam g.seam (a, a), r)) =
              some (S.map (Manifold.boundarySum P Q) (S.sumEquiv _ _ (cP, cQ))) ∧
            S.glueAlong h' r = some cX := by
  obtain ⟨h, hproj, hval⟩ := ((S.assembles_shuffle y y rP rQ).comp (HP.sum HQ)).comp_homeo
    (Manifold.boundarySum P Q)
  obtain ⟨h', hproj', hval'⟩ := HR
  refine ⟨_, h, h', fun p => ?_, fun r => ?_, y, _, hval, hval'⟩
  · refine (hproj _).trans ?_
    rcases p with p | p
    · exact Subtype.ext (hfst p).symm
    · exact Subtype.ext (hsnd p).symm
  · refine (congrArg Subtype.val (hproj' r)).trans ((hR r).trans (congrArg g.proj ?_))
    refine Eq.trans ?_ (congrArg Subtype.val (hproj _)).symm
    rcases r with r | r <;> rfl

end SystemOfFields

end BlobComplex

end
