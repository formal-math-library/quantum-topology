/-
Consequences of the relations that present a BP Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Universal

/-!
# Words in the structure morphisms of a BP Hopf algebra

The formula for the copairing follows from the coproduct of the inverse ribbon morphism and the
axioms of a Hopf algebra, and words with equal values in the generating BP Hopf algebra are
congruent.

## Main results

* `CategoryTheory.PROB.BPRelations.copairing_congr`: the formula for the copairing.
* `CategoryTheory.PROB.BPRelations.congr_of_interp`: values in the generating algebra decide.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.PROB.BPRelations

section General

variable {G : ℕ → ℕ → Type} {R R' : ∀ a b : ℕ, Word G a b → Word G a b → Prop}

/-- A congruence that contains the relations contains what they generate. -/
theorem congr_mono (hR : ∀ {a b : ℕ} {f g : Word G a b}, R a b f g → Congr R' f g) {a b : ℕ}
    {f g : Word G a b} (h : Congr R f g) : Congr R' f g := by
  induction h with
  | rel h => exact hR h
  | refl f => exact .refl f
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => exact .comp_congr ih ih'
  | tensor_congr _ _ ih ih' => exact .tensor_congr ih ih'
  | id_comp f => exact .id_comp f
  | comp_id f => exact .comp_id f
  | assoc f g h => exact .assoc f g h
  | tensor_id a b => exact .tensor_id a b
  | tensor_comp f g f' g' => exact .tensor_comp f g f' g'
  | tensor_assoc f g h => exact .tensor_assoc f g h
  | zero_tensor f => exact .zero_tensor f
  | tensor_zero f => exact .tensor_zero f
  | braid_inv a b => exact .braid_inv a b
  | inv_braid a b => exact .inv_braid a b
  | braid_natural f g => exact .braid_natural f g
  | braid_add_right a b c => exact .braid_add_right a b c
  | braid_add_left a b c => exact .braid_add_left a b c

/-- A word that is congruent to its square and has a right inverse is congruent to the identity. -/
theorem congr_id_of_idem {n : ℕ} {f g : Word G n n} (h : Congr R f (f.comp f))
    (hg : Congr R (f.comp g) (.id n)) : Congr R f (.id n) :=
  (Congr.comp_id f).symm.trans <| (Congr.comp_congr (.refl f) hg.symm).trans <|
    (Congr.assoc _ _ _).symm.trans <| (Congr.comp_congr h.symm (.refl g)).trans hg

/-- Crossing no strands with no strands is doing nothing. -/
theorem braid_zero : Congr R (.braid 0 0) (.id 0) := by
  refine congr_id_of_idem ?_ (Congr.braid_inv 0 0)
  refine (Congr.braid_add_right 0 0 0).trans ((Congr.id_comp _).trans
    (.comp_congr (.tensor_zero _) ((Congr.id_comp _).trans ?_)))
  exact (Congr.zero_tensor (Word.braid 0 0)).trans (.id_comp _)

/-- A strand that crosses the empty block is a plain strand. -/
theorem braid_one_zero : Congr R (.braid 1 0) (.id 1) := by
  refine congr_id_of_idem (g := Word.braidInv 1 0) ?_ (.braid_inv 1 0)
  refine (Congr.braid_add_right 1 0 0).trans ((Congr.id_comp _).trans ?_)
  refine Congr.comp_congr (.tensor_zero _) ((Congr.id_comp _).trans ?_)
  exact (Congr.zero_tensor (Word.braid 1 0)).trans (.id_comp _)

/-- The empty block crosses a strand without effect. -/
theorem braid_zero_one : Congr R (.braid 0 1) (.id 1) := by
  refine congr_id_of_idem (g := Word.braidInv 0 1) ?_ (.braid_inv 0 1)
  refine (Congr.braid_add_left 0 0 1).trans ((Congr.id_comp _).trans ?_)
  refine Congr.comp_congr ?_ ((Congr.id_comp _).trans ?_)
  · exact (Congr.comp_id _).symm.trans ((Congr.zero_tensor (Word.braid 0 1)).trans (.id_comp _))
  · exact (Congr.comp_id _).trans (.tensor_zero _)

/-- Two strands that have just been created may be crossed. -/
theorem create_braidInv (u : Word G 0 1) :
    Congr R ((u.tensor u).comp (.braidInv 1 1)) (u.tensor u) := by
  have h : Congr R ((u.tensor u).comp (.braid 1 1)) (u.tensor u) :=
    (Congr.braid_natural u u).trans ((Congr.comp_congr braid_zero (.refl _)).trans (.id_comp _))
  refine (Congr.comp_congr h.symm (.refl _)).trans ((Congr.assoc _ _ _).trans ?_)
  exact (Congr.comp_congr (.refl _) (.braid_inv 1 1)).trans (.comp_id _)

end General

open FreeBPHopfCat

variable {R : ∀ a b : ℕ, Word Op a b → Word Op a b → Prop}

/-- Between two units the monodromy is the copairing. -/
theorem unit_monodromyWord (h : Congr R ((ηw.tensor iw).comp μw) iw)
    (h' : Congr R ((iw.tensor ηw).comp μw) iw) :
    Congr R ((ηw.tensor ηw).comp monodromyWord) ww := by
  have e₁ : Congr R ((ηw.tensor ηw).comp ((iw.tensor ww).tensor iw))
      ((ηw.tensor ww).tensor ηw) := by
    refine (Congr.comp_congr (.tensor_congr (Congr.tensor_zero ηw).symm (.refl _))
      (.refl _)).trans ?_
    refine (Congr.tensor_comp _ _ _ _).symm.trans (.tensor_congr ?_ (.comp_id _))
    exact (Congr.tensor_comp _ _ _ _).symm.trans (.tensor_congr (.comp_id _) (.id_comp _))
  have e₂ : Congr R ((ηw.tensor ww).tensor ηw)
      (ww.comp ((ηw.tensor iw).tensor (iw.tensor ηw))) := by
    have a : Congr R ((ηw.tensor ww).tensor ηw)
        ((((Word.id 0).tensor ww).tensor (.id 0)).comp ((ηw.tensor (.id 2)).tensor ηw)) := by
      refine .trans (.tensor_congr ?_ (Congr.id_comp _).symm) (.tensor_comp _ _ _ _)
      exact .trans (.tensor_congr (Congr.id_comp _).symm (Congr.comp_id _).symm)
        (.tensor_comp _ _ _ _)
    have b : Congr R (((Word.id 0).tensor ww).tensor (.id 0)) ww :=
      (Congr.tensor_zero _).trans
        ((Congr.comp_id _).symm.trans ((Congr.zero_tensor ww).trans (.id_comp _)))
    have c : Congr R ((ηw.tensor (.id 2)).tensor ηw)
        ((ηw.tensor iw).tensor (iw.tensor ηw)) := by
      refine .trans (.tensor_congr (.tensor_congr (.refl _) (Congr.tensor_id 1 1).symm) (.refl _)) ?_
      refine (Congr.tensor_congr (f' := (ηw.tensor iw).tensor iw) ?_ (.refl _)).trans ?_
      · exact (Congr.id_comp _).symm.trans ((Congr.tensor_assoc ηw iw iw).symm.trans (.comp_id _))
      · exact (Congr.comp_id _).symm.trans
          ((Congr.tensor_assoc (ηw.tensor iw) iw ηw).trans (.id_comp _))
    exact a.trans (.comp_congr b c)
  have e₃ : Congr R (((ηw.tensor iw).tensor (iw.tensor ηw)).comp (μw.tensor μw)) (.id 2) :=
    (Congr.tensor_comp _ _ _ _).symm.trans ((Congr.tensor_congr h h').trans (.tensor_id 1 1))
  refine (Congr.assoc _ _ _).symm.trans ((Congr.comp_congr (e₁.trans e₂) (.refl _)).trans ?_)
  exact (Congr.assoc _ _ _).trans ((Congr.comp_congr (.refl _) e₃).trans (.comp_id _))

/-- The formula for the copairing follows from the coproduct of the inverse ribbon morphism and the
axioms of a Hopf algebra. -/
theorem copairing_congr (h : Congr R ((ηw.tensor iw).comp μw) iw)
    (h' : Congr R ((iw.tensor ηw).comp μw) iw) (hη : Congr R (ηw.comp Δw) (ηw.tensor ηw))
    (hv : Congr R (v'w.comp vw) iw)
    (h8 : Congr R (v'w.comp Δw)
      (Δw.comp ((Word.braidInv 1 1).comp (monodromyWord.comp (v'w.tensor v'w))))) :
    Congr R ww (ηw.comp (v'w.comp (Δw.comp (vw.tensor vw)))) := by
  have e : Congr R (ηw.comp (v'w.comp Δw)) (ww.comp (v'w.tensor v'w)) := by
    refine (Congr.comp_congr (.refl _) h8).trans ((Congr.assoc _ _ _).symm.trans ?_)
    refine (Congr.comp_congr hη (.refl _)).trans ((Congr.assoc _ _ _).symm.trans ?_)
    refine (Congr.comp_congr (create_braidInv ηw) (.refl _)).trans
      ((Congr.assoc _ _ _).symm.trans ?_)
    exact .comp_congr (unit_monodromyWord h h') (.refl _)
  refine .symm ((Congr.comp_congr (.refl _) (Congr.assoc _ _ _).symm).trans
    ((Congr.assoc _ _ _).symm.trans ((Congr.comp_congr e (.refl _)).trans
      ((Congr.assoc _ _ _).trans ?_))))
  refine (Congr.comp_congr (.refl _) ?_).trans (.comp_id ww)
  exact (Congr.tensor_comp _ _ _ _).symm.trans ((Congr.tensor_congr hv hv).trans (.tensor_id 1 1))

/-- Words with equal values in the generating BP Hopf algebra are congruent. -/
theorem congr_of_interp {a b : ℕ} {f g : Word Op a b}
    (h : Word.interp gen bpHopfObj.opInterp f = Word.interp gen bpHopfObj.opInterp g) :
    Congr FreeBPHopfCat.Relation f g := by
  have hid : BPHopfObj.IsMappedTo (𝟭 FreeBPHopfCat) bpHopfObj bpHopfObj := by
    refine ⟨Iso.refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp
  obtain ⟨φ, -⟩ := FreeBPHopfCat.exists_iso_of_isMappedTo bpHopfObj _ (𝟭 FreeBPHopfCat)
    bpHopfObj.isMappedTo_liftOfInterp hid
  refine Presented.homMk_eq_iff.1 ((cancel_epi (φ.hom.app _)).1 ?_)
  exact (φ.hom.naturality (Presented.homMk f)).symm.trans
    ((congrArg (· ≫ φ.hom.app _) h).trans (φ.hom.naturality (Presented.homMk g)))

end CategoryTheory.PROB.BPRelations
