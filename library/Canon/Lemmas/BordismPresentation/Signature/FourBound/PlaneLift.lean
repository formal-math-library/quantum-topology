/-
Maps of the plane applied to the first two coordinates of `ℝ × (ℝ × Y)`, and inverse coordinates
of the end of a filling.
-/
import Canon.Lemmas.Bordism.OpenSurgery.LineEnd
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Filling
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# Plane maps over a closed 3-manifold

A map `γ` of the plane acts on `ℝ × (ℝ × Y)`; it is a local diffeomorphism where `γ` is.  The
coordinates of the end of a filling are a local diffeomorphism which preserves orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB

variable {Y : ClosedOrientedManifold 3}

/-- The map of `ℝ × (ℝ × Y)` which applies `γ` to the first two coordinates. -/
def lift (γ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × (ℝ × Y.carrier)) : ℝ × (ℝ × Y.carrier) :=
  ((γ (p.1, p.2.1)).1, ((γ (p.1, p.2.1)).2, p.2.2))

/-- The plane as a product of lines and as a vector space. -/
def planeSelf : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
  Diffeomorph.mk (Equiv.refl _) (contMDiff_fst.prodMk_space contMDiff_snd)
    (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff)

/-- The reassociation of the two lines and `Y`. -/
def planeAssoc : ((ℝ × ℝ) × Y.carrier) ≃ₘ^∞⟮(𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))⟯ (ℝ × (ℝ × Y.carrier)) :=
  Diffeomorph.mk (Equiv.prodAssoc ℝ ℝ Y.carrier)
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
    ((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))

/-- A lifted map is a local diffeomorphism where the plane map is one. -/
theorem isLocalDiffeomorphAt_lift {γ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × (ℝ × Y.carrier)}
    (hγ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (p.1, p.2.1)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3)))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) ∞ (lift γ) p := by
  let asc := planeAssoc (Y := Y)
  have h₁ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (planeSelf.symm ∘ γ ∘ planeSelf) (p.1, p.2.1) :=
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (planeSelf.isLocalDiffeomorph _) hγ) (planeSelf.symm.isLocalDiffeomorph _)
  have h₂ := h₁.prodMap ((Diffeomorph.refl (𝓡 3) Y.carrier ∞).isLocalDiffeomorph p.2.2)
  exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
    (asc.symm.isLocalDiffeomorph p) h₂) (asc.isLocalDiffeomorph _)

/-- The quarter turn `(s, t) ↦ (-t, s)`, lifted, preserves orientation. -/
theorem preserves_lift_turn :
    (Manifold.lineOrientation.prod (Manifold.lineOrientation.prod Y.orientation)).Preserves
      (Manifold.lineOrientation.prod (Manifold.lineOrientation.prod Y.orientation))
      (lift (Y := Y) fun q => (-q.2, q.1)) := by
  intro p
  let asc := planeAssoc (Y := Y)
  let L := Manifold.lineOrientation.prod Manifold.lineOrientation
  have hasc : (L.prod Y.orientation).Preserves
      (Manifold.lineOrientation.prod (Manifold.lineOrientation.prod Y.orientation)) asc :=
    Manifold.Orientation.preserves_prodAssoc _ _ _
  have hn : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) t := fun t =>
    mdifferentiableAt_iff_differentiableAt.2 differentiableAt_id.neg
  have hq : ∀ w : ℝ × ℝ, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun w : ℝ × ℝ => (w.2, -w.1)) w := fun w =>
    mdifferentiableAt_snd.prodMk ((hn w.1).comp w mdifferentiableAt_fst)
  -- three quarter turns
  have h₂ : ∀ w : ℝ × ℝ, L.PreservesAt L (fun w : ℝ × ℝ => (-w.1, -w.2)) w := fun w => by
    have h := Manifold.Orientation.PreservesAt.comp (f := fun w : ℝ × ℝ => (w.2, -w.1))
      (g := fun w : ℝ × ℝ => (w.2, -w.1)) (preservesAt_quarterTurn (w.2, -w.1))
      (preservesAt_quarterTurn w) (hq _) (hq _)
    exact h.congr_of_eventuallyEq (.of_forall fun _ => rfl)
  have h₃ : ∀ w : ℝ × ℝ, L.PreservesAt L (fun w : ℝ × ℝ => (-w.2, w.1)) w := fun w => by
    have h := Manifold.Orientation.PreservesAt.comp (f := fun w : ℝ × ℝ => (w.2, -w.1))
      (g := fun w : ℝ × ℝ => (-w.1, -w.2)) (h₂ (w.2, -w.1)) (preservesAt_quarterTurn w)
      (((hn _).comp _ mdifferentiableAt_fst).prodMk ((hn _).comp _ mdifferentiableAt_snd)) (hq _)
    exact h.congr_of_eventuallyEq (.of_forall fun x => by simp)
  have hd : ∀ w : ℝ × ℝ, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun w : ℝ × ℝ => (-w.2, w.1)) w := fun w =>
    ((hn w.2).comp w mdifferentiableAt_snd).prodMk mdifferentiableAt_fst
  have h₄ : (L.prod Y.orientation).PreservesAt (L.prod Y.orientation)
      (Prod.map (fun w : ℝ × ℝ => (-w.2, w.1)) id) (asc.symm p) :=
    (h₃ _).prodMap (Manifold.Orientation.preservesAt_id _ _) (hd _) mdifferentiableAt_id
  have hsymm : (Manifold.lineOrientation.prod
      (Manifold.lineOrientation.prod Y.orientation)).PreservesAt (L.prod Y.orientation)
      asc.symm p := hasc.diffeomorph_symm p
  exact (((hasc _).comp h₄ (asc.mdifferentiable (by simp) _)
    ((hd _).prodMap mdifferentiableAt_id)).comp hsymm
      ((asc.mdifferentiable (by simp) _).comp _ ((hd _).prodMap mdifferentiableAt_id))
      (asc.symm.mdifferentiable (by simp) _)).congr_of_eventuallyEq (.of_forall fun _ => rfl)

/-- A product of affine maps of the lines, lifted, preserves orientation when its slopes have
the same sign. -/
theorem preserves_lift_affine {a b : ℝ → ℝ} {u : ℝ} (hu : u = 1 ∨ u = -1)
    (ha : ∀ t, HasDerivAt a u t) (hb : ∀ t, HasDerivAt b u t) :
    (Manifold.lineOrientation.prod (Manifold.lineOrientation.prod Y.orientation)).Preserves
      (Manifold.lineOrientation.prod (Manifold.lineOrientation.prod Y.orientation))
      (lift (Y := Y) fun q => (a q.1, b q.2)) := by
  have had : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a t := fun t =>
    mdifferentiableAt_iff_differentiableAt.2 (ha t).differentiableAt
  have hbd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) b t := fun t =>
    mdifferentiableAt_iff_differentiableAt.2 (hb t).differentiableAt
  intro p
  have hid := Manifold.Orientation.preservesAt_id Y.orientation p.2.2
  have hmid : MDifferentiableAt (𝓡 3) (𝓡 3) (id : Y.carrier → Y.carrier) p.2.2 :=
    mdifferentiableAt_id
  rcases hu with rfl | rfl
  · exact (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (ha p.1) one_pos _).prodMap
      ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hb p.2.1) one_pos _).prodMap
        (o₂' := Y.orientation) hid (hbd _) hmid) (had _) ((hbd _).prodMap hmid)
  · have h := (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (ha p.1)
      (by norm_num : (-1 : ℝ) < 0)
      ((Module.Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (Module.finrank_self ℝ).symm)).orientation).prodMap
      ((Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hb p.2.1)
        (by norm_num : (-1 : ℝ) < 0)
        ((Module.Basis.singleton (Fin 1) ℝ).reindex
          (finCongr (Module.finrank_self ℝ).symm)).orientation).prodMap
        (o₂' := Y.orientation) hid (hbd _) hmid) (had _) ((hbd _).prodMap hmid)
    rw [Manifold.Orientation.neg_prod, Manifold.Orientation.neg_prod,
      Manifold.Orientation.prod_neg, Manifold.Orientation.neg_neg] at h
    exact h

namespace Filling

variable [Nonempty Y.carrier] (F : Filling Y)

/-- The coordinates of the end are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_coord {x : F.carrier} (hx : x ∈ range F.endMap) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F.coord x := by
  obtain ⟨p, rfl⟩ := hx
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (F.isLocalDiffeomorph_endMap p) ?_
  rw [show F.coord ∘ F.endMap = id from funext F.coord_endMap]
  exact (Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y.carrier) ∞).isLocalDiffeomorph p

/-- The coordinates of the end preserve orientation. -/
theorem preservesAt_coord {x : F.carrier} (hx : x ∈ range F.endMap) :
    F.orientation.PreservesAt (Manifold.lineOrientation.prod Y.orientation) F.coord x := by
  obtain ⟨p, rfl⟩ := hx
  refine Manifold.Orientation.PreservesAt.of_comp_right (F.preserves_endMap p) ?_
    ((F.contMDiffAt_coord (mem_range_self p)).mdifferentiableAt (by simp))
    ((F.isLocalDiffeomorph_endMap.contMDiff p).mdifferentiableAt (by simp))
  rw [show F.coord ∘ F.endMap = id from funext F.coord_endMap]
  exact Manifold.Orientation.preservesAt_id _ _

end Filling

end BordismPresentation.Signature
