/-
Gluing pieces with boundaries in three parts, and reflecting cylinders.
-/
import Canon.Lemmas.ChainFactorization.Gluing.LowerBoundary
import Canon.Lemmas.ChainFactorization.Gluing.SumStages

/-!
# Gluing pieces with boundaries in three parts

If the boundary fields of two pieces are assembled from a part away from the seam, the seam and a
side, and the two sides assemble, the pieces glue and the boundary field of the result is
assembled from the two outer parts and the joint side.
-/

open Set Topology

noncomputable section

namespace BlobComplex

/-- Turning a cylinder round. -/
def Manifold.cylinderFlip {k : ℕ} (Y : Manifold k) {s t s' t' : ℝ} (h : s < t) (h' : s' < t')
    (hs : s' = 1 - t) (ht : t' = 1 - s) : Y.cylinder h ≃ₜ Y.cylinder h' where
  toFun q := (q.1, ⟨1 - q.2, by have := q.2.2.2; linarith, by have := q.2.2.1; linarith⟩)
  invFun q := (q.1, ⟨1 - q.2, by have := q.2.2.2; linarith, by have := q.2.2.1; linarith⟩)
  left_inv q := Prod.ext rfl (Subtype.ext (sub_sub_cancel 1 (q.2 : ℝ)))
  right_inv q := Prod.ext rfl (Subtype.ext (sub_sub_cancel 1 (q.2 : ℝ)))
  continuous_toFun := continuous_fst.prodMk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun := continuous_fst.prodMk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

/-- Turning a side round. -/
def Manifold.sideFlip {k : ℕ} (Y : Manifold k) {s t s' t' : ℝ} (h : s < t) (h' : s' < t')
    (hs : s' = 1 - t) (ht : t' = 1 - s) : Y.side h ≃ₜ Y.side h' where
  toFun q := (q.1, ⟨1 - q.2, by have := q.2.2.2; linarith, by have := q.2.2.1; linarith⟩)
  invFun q := (q.1, ⟨1 - q.2, by have := q.2.2.2; linarith, by have := q.2.2.1; linarith⟩)
  left_inv q := Prod.ext rfl (Subtype.ext (sub_sub_cancel 1 (q.2 : ℝ)))
  right_inv q := Prod.ext rfl (Subtype.ext (sub_sub_cancel 1 (q.2 : ℝ)))
  continuous_toFun := continuous_fst.prodMk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun := continuous_fst.prodMk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields n)

/-- A homeomorphism of sides over the identity keeps the product fields. -/
theorem map_sideField : ∀ {k : ℕ} (Y : Manifold k) (hk : k ≤ n) (d : S.BoundaryValue Y)
    {s t s' t' : ℝ} (h : s < t) (h' : s' < t') (e : Y.side h ≃ₜ Y.side h'),
    (∀ q, (e q).1 = q.1) → S.map e (S.sideField Y hk d h) = S.sideField Y hk d h'
  | 0, Y, hk, _, _, _, _, _, _, h', _, _ => by
    obtain ⟨u⟩ := S.nonempty_unique_field (Y.side h') hk (inferInstanceAs (IsEmpty (↥Y.rim × _)))
    exact (u.uniq _).trans (u.uniq _).symm
  | _ + 1, Y, hk, d, _, _, _, _, h, h', e, he =>
    (S.map_trans _ _ _).symm.trans
      (S.map_cylinder_prod Y.boundary hk d h'
        ((Y.boundary.cylinderHomeo h : Y.boundary.prodInterval ≃ₜ Y.side h).trans e)
        fun q => he _)

/-- Turning a cylinder round exchanges the ends of its boundary field. -/
theorem assembles_cylinderFlip {k : ℕ} (Y : Manifold k) (hk : k ≤ n) (d : S.BoundaryValue Y)
    {s t s' t' : ℝ} (h : s < t) (h' : s' < t') (hs : s' = 1 - t) (ht : t' = 1 - s)
    {a b : S.Field Y} {e : S.Field (Y.cylinder h).boundary}
    (H : S.Assembles (Y.cylinderParts h)
      (S.sumEquiv _ _ (S.sumEquiv Y Y (a, b), S.sideField Y hk d h)) e) :
    S.Assembles (Y.cylinderParts h')
      (S.sumEquiv _ _ (S.sumEquiv Y Y (b, a), S.sideField Y hk d h'))
      (S.map (Manifold.boundaryMap (Y.cylinderFlip h h' hs ht)) e) := by
  have h₁ := Assembles.homeo (S := S)
    (Manifold.sumMap (Manifold.swap Y Y) (Y.sideFlip h' h (by linarith) (by linarith)))
    (S.sumEquiv _ _ (S.sumEquiv Y Y (b, a), S.sideField Y hk d h'))
  rw [show S.map (Manifold.sumMap (Manifold.swap Y Y)
      (Y.sideFlip h' h (by linarith) (by linarith))) _ =
      S.sumEquiv _ _ (S.sumEquiv Y Y (a, b), S.sideField Y hk d h) from
    (S.map_sumEquiv _ _ _ _).trans (congrArg _ (Prod.ext (S.map_sumComm Y Y b a)
      (S.map_sideField Y hk d h' h _ fun _ => rfl)))] at h₁
  refine ((h₁.comp H).comp_homeo (Manifold.boundaryMap (Y.cylinderFlip h h' hs ht))).congr_map
    fun q => Subtype.ext ?_
  rcases q with (q | q) | q <;> refine Prod.ext rfl (Subtype.ext ?_)
  · show 1 - t = s'
    linarith
  · show 1 - s = t'
    linarith
  · exact sub_sub_cancel 1 (q.2 : ℝ)

/-- Boundary fields of pieces in three parts are cut open from the one assembled from the outer
parts and the joint side. -/
theorem exists_cutOpen_of_parts {k : ℕ} {P Q Z : Manifold (k + 1)} (g : Gluing (P.sum Q) Z)
    {A C S₁ S₂ S₃ : Manifold k} {f₁ : (A.sum g.seam).sum S₁ → P.boundary}
    {f₂ : (g.seam.sum C).sum S₂ → Q.boundary} {f₃ : (A.sum C).sum S₃ → Z.boundary}
    {σ : S₁.sum S₂ → S₃} {a : S.Field A} {b : S.Field g.seam} {c : S.Field C} {s₁ : S.Field S₁}
    {s₂ : S.Field S₂} {s₃ : S.Field S₃} {cP : S.Field P.boundary} {cQ : S.Field Q.boundary}
    {cZ : S.Field Z.boundary}
    (H₁ : S.Assembles f₁ (S.sumEquiv _ _ (S.sumEquiv _ _ (a, b), s₁)) cP)
    (H₂ : S.Assembles f₂ (S.sumEquiv _ _ (S.sumEquiv _ _ (b, c), s₂)) cQ)
    (H₃ : S.Assembles f₃ (S.sumEquiv _ _ (S.sumEquiv _ _ (a, c), s₃)) cZ)
    (Hσ : S.Assembles σ (S.sumEquiv _ _ (s₁, s₂)) s₃)
    (hfst : ∀ y, (g.fst y).1 = Sum.inl (f₁ (Sum.inl (Sum.inr y))).1)
    (hsnd : ∀ y, (g.snd y).1 = Sum.inr (f₂ (Sum.inl (Sum.inl y))).1)
    (hA : ∀ x, (f₃ (Sum.inl (Sum.inl x))).1 = g.proj (Sum.inl (f₁ (Sum.inl (Sum.inl x))).1))
    (hC : ∀ x, (f₃ (Sum.inl (Sum.inr x))).1 = g.proj (Sum.inr (f₂ (Sum.inl (Sum.inr x))).1))
    (h₁ : ∀ x, (f₃ (Sum.inr (σ (Sum.inl x)))).1 = g.proj (Sum.inl (f₁ (Sum.inr x)).1))
    (h₂ : ∀ x, (f₃ (Sum.inr (σ (Sum.inr x)))).1 = g.proj (Sum.inr (f₂ (Sum.inr x)).1)) :
    ∃ (R : Manifold k) (h : GluingSequence ((g.seam.sum g.seam).sum R) (P.sum Q).boundary)
      (h' : GluingSequence R Z.boundary),
      (∀ p, h.proj (Sum.inl p) = g.seams p) ∧
        (∀ r, (h'.proj r).1 = g.proj (h.proj (Sum.inr r)).1) ∧
          ∃ y r, S.glueAlong h (S.sumEquiv _ R (S.sumEquiv g.seam g.seam (y, y), r)) =
              some (S.map (Manifold.boundarySum P Q) (S.sumEquiv _ _ (cP, cQ))) ∧
            S.glueAlong h' r = some cZ := by
  have r₁ := Assembles.homeo (S := S) ((Manifold.assoc g.seam A S₁).symm.trans
    (Manifold.sumMap (Manifold.swap g.seam A) (Homeomorph.refl S₁)))
    (S.sumEquiv _ _ (b, S.sumEquiv A S₁ (a, s₁)))
  rw [show S.map ((Manifold.assoc g.seam A S₁).symm.trans
      (Manifold.sumMap (Manifold.swap g.seam A) (Homeomorph.refl S₁)))
        (S.sumEquiv _ _ (b, S.sumEquiv A S₁ (a, s₁))) =
      S.sumEquiv _ _ (S.sumEquiv A g.seam (a, b), s₁) from
    (S.map_trans _ _ _).trans ((congrArg _ (S.map_sumAssoc_symm _ _ _ b a s₁)).trans
      ((S.map_sumEquiv _ _ _ _).trans
        (congrArg _ (Prod.ext (S.map_sumComm g.seam A b a) (S.map_refl S₁ s₁)))))] at r₁
  have r₂ := Assembles.homeo (S := S) (Manifold.assoc g.seam C S₂).symm
    (S.sumEquiv _ _ (b, S.sumEquiv C S₂ (c, s₂)))
  rw [S.map_sumAssoc_symm] at r₂
  have hid := Assembles.homeo (S := S) (Homeomorph.refl (A.sum C)) (S.sumEquiv A C (a, c))
  rw [S.map_refl] at hid
  refine S.exists_cutOpen_of_assembles g (r₁.comp H₁) (r₂.comp H₂)
    (((S.assembles_shuffle a s₁ c s₂).comp (hid.sum Hσ)).comp H₃) hfst hsnd ?_
  rintro ((r | r) | (r | r))
  exacts [hA r, h₁ r, hC r, h₂ r]

/-- Pieces with boundary fields in three parts glue. -/
theorem exists_glue_of_parts {k : ℕ} {P Q Z : Manifold (k + 1)} (g : Gluing (P.sum Q) Z)
    {A C S₁ S₂ S₃ : Manifold k} {f₁ : (A.sum g.seam).sum S₁ → P.boundary}
    {f₂ : (g.seam.sum C).sum S₂ → Q.boundary} {f₃ : (A.sum C).sum S₃ → Z.boundary}
    {σ : S₁.sum S₂ → S₃} {a : S.Field A} {b : S.Field g.seam} {c : S.Field C} {s₁ : S.Field S₁}
    {s₂ : S.Field S₂} {s₃ : S.Field S₃} {cP : S.Field P.boundary} {cQ : S.Field Q.boundary}
    {cZ : S.Field Z.boundary}
    (H₁ : S.Assembles f₁ (S.sumEquiv _ _ (S.sumEquiv _ _ (a, b), s₁)) cP)
    (H₂ : S.Assembles f₂ (S.sumEquiv _ _ (S.sumEquiv _ _ (b, c), s₂)) cQ)
    (H₃ : S.Assembles f₃ (S.sumEquiv _ _ (S.sumEquiv _ _ (a, c), s₃)) cZ)
    (Hσ : S.Assembles σ (S.sumEquiv _ _ (s₁, s₂)) s₃)
    (hfst : ∀ y, (g.fst y).1 = Sum.inl (f₁ (Sum.inl (Sum.inr y))).1)
    (hsnd : ∀ y, (g.snd y).1 = Sum.inr (f₂ (Sum.inl (Sum.inl y))).1)
    (hA : ∀ x, (f₃ (Sum.inl (Sum.inl x))).1 = g.proj (Sum.inl (f₁ (Sum.inl (Sum.inl x))).1))
    (hC : ∀ x, (f₃ (Sum.inl (Sum.inr x))).1 = g.proj (Sum.inr (f₂ (Sum.inl (Sum.inr x))).1))
    (h₁ : ∀ x, (f₃ (Sum.inr (σ (Sum.inl x)))).1 = g.proj (Sum.inl (f₁ (Sum.inr x)).1))
    (h₂ : ∀ x, (f₃ (Sum.inr (σ (Sum.inr x)))).1 = g.proj (Sum.inr (f₂ (Sum.inr x)).1))
    {x : S.Field P} {z : S.Field Q} (hx : S.bd x = cP) (hz : S.bd z = cQ) :
    ∃ w, S.glue g (S.sumEquiv P Q (x, z)) = some w ∧ S.bd w = cZ := by
  obtain ⟨R, h, h', hs, hr, y, r, hval, hval'⟩ :=
    S.exists_cutOpen_of_parts g H₁ H₂ H₃ Hσ hfst hsnd hA hC h₁ h₂
  rw [← hx, ← hz, ← S.bd_sumEquiv] at hval
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (S.isSome_glue g R h hs _ y r hval)
  exact ⟨w, hw,
    Option.some.inj ((S.bd_glue g R h h' hs hr _ w y r hval hw).symm.trans hval')⟩

end SystemOfFields

end BlobComplex

end
