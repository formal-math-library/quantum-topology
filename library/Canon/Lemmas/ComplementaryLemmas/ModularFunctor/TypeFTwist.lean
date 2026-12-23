import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.JoinTwist
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.SeamAngle
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.SeamArc
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.TypeFMove

/-!
# A twist about the joining circle spoils the type `F`

The rotation of the sphere with four holes, which is a move of type `F`, is no longer of type `F` if
it is followed by a Dehn twist about the circle that joins the two pairs of pants.  The two moves
have the same values on the boundary circles; they differ on the seams.

## Main results

* `ComplementaryLemmas.isFMoveOn_param`: the outer circles go as in the move `F`.
* `ComplementaryLemmas.not_isTypeF_twistedRotationHom`: the twisted rotation is not of type `F`.
-/

open Set Topology ExtendedSurface ModularFunctor StandardSurfaceConstruction unitInterval
open ModularFunctor.LabelSet

noncomputable section

namespace ComplementaryLemmas

section Twist

variable {P : StdS 3} {ρ : Auto P} {W : StdS 4}

/-- A function without zeros: the difference to the centre of a hole. -/
def holeFun (W : StdS 4) (x : W.Q.carrier) : ℂ := (regionChart W x : ℂ) - ((5 / 18 : ℝ) : ℂ)

/-- The difference is continuous. -/
theorem continuous_holeFun : Continuous (holeFun W) :=
  (continuous_subtype_val.comp (regionChart W).continuous).sub continuous_const

/-- The difference has no zero, as the centre of the hole is not a point of the surface. -/
theorem holeFun_ne_zero (x : W.Q.carrier) : holeFun W x ≠ 0 := fun h => by
  have h1 := ((pantsPlane_mem_iff _).1 (regionChart W x).2).2.2.1
  rw [show (regionChart W x : ℂ) - ((5 / 18 : ℝ) : ℂ) = 0 from h, norm_zero] at h1
  norm_num at h1

/-- If a map `g`, followed by a map `t` that fixes the second pair of pants, takes seams to seams in
one system of seams, and `g` takes seams to seams in another one, then `t` does not change the
winding of the seam `2` of the first pair of pants. -/
theorem logChange_eq_of_seams (hρ : IsRot P ρ) {g t : W.Q.carrier → W.Q.carrier}
    (hg : Continuous g) (hg1 : ∀ s, g (pantsGlue P ρ W (.inr (P.Q.param (P.Q.numbering 1) s))) =
      pantsGlue P ρ W (.inl (P.Q.param (P.Q.numbering 2) s)))
    (hg2 : ∀ s, g (pantsGlue P ρ W (.inr (P.Q.param (P.Q.numbering 2) s))) =
      pantsGlue P ρ W (.inr (P.Q.param (P.Q.numbering 1) s)))
    (ht : Continuous t) (ht1 : ∀ y, t (pantsGlue P ρ W (.inr y)) = pantsGlue P ρ W (.inr y))
    (ht2 : ∀ s, t (pantsGlue P ρ W (.inl (P.Q.param (P.Q.numbering 2) s))) =
      pantsGlue P ρ W (.inl (P.Q.param (P.Q.numbering 2) s)))
    {f : W.Q.carrier → ℂ} (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) {S S' : P.Q.Seams}
    (h : logChange (fun u => f (t (g (pantsGlue P ρ W (.inr (S.seam 1 u)))))) =
      logChange (fun u => f (pantsGlue P ρ W (.inl (S.seam 2 u)))) +
        logChange fun u => f (pantsGlue P ρ W (.inr (S.seam 0 u))))
    (h' : logChange (fun u => f (t (g (pantsGlue P ρ W (.inr (S'.seam 1 u)))))) =
      logChange (fun u => f (t (pantsGlue P ρ W (.inl (S'.seam 2 u))))) +
        logChange fun u => f (t (pantsGlue P ρ W (.inr (S'.seam 0 u))))) :
    logChange (fun u => f (t (pantsGlue P ρ W (.inl (S'.seam 2 u))))) =
      logChange fun u => f (pantsGlue P ρ W (.inl (S'.seam 2 u))) := by
  have d1 := logChange_seam_sub_seam S S' (f := fun x => f (t (g (pantsGlue P ρ W (.inr x)))))
    (by fun_prop) (fun x => hf0 _) 1
  have d2 := logChange_seam_sub_seam S S' (f := fun x => f (pantsGlue P ρ W (.inl x)))
    (by fun_prop) (fun x => hf0 _) 2
  have d0 := logChange_seam_sub_seam S S' (f := fun x => f (pantsGlue P ρ W (.inr x)))
    (by fun_prop) (fun x => hf0 _) 0
  have r1 : finRotate 3 1 = 2 := rfl
  have r2 : finRotate 3 2 = 0 := rfl
  have r0 : finRotate 3 0 = 1 := rfl
  have hcirc : ∀ s, pantsGlue P ρ W (.inl (P.Q.param (P.Q.numbering 0) s)) =
      pantsGlue P ρ W (.inr (P.Q.param (P.Q.numbering 0) (stdPLCircle.reflect s))) := fun s =>
    (pantsGlue_eq_iff_exists P W hρ _ _).2 (.inr (.inl ⟨s, rfl, rfl⟩))
  simp only [r1, r2, r0, hg1, hg2, ht1, ht2, hcirc, reflect_circle_symm, neg_neg] at d1 d2 d0 h h'
  linear_combination -h' + h + d1 - d2 - d0

/-- The twist changes the winding of the seam `2` of the first pair of pants. -/
theorem logChange_joinHomeo_ne (hρ : IsRot P ρ) (S : P.Q.Seams) :
    logChange (fun u => holeFun W (joinHomeo W (pantsGlue P ρ W (.inl (S.seam 2 u))))) ≠
      logChange fun u => holeFun W (pantsGlue P ρ W (.inl (S.seam 2 u))) := by
  have h0 := S.seam_zero 2
  have h1 : S.seam 2 1 = P.Q.param (P.Q.numbering 0) _ := S.seam_one 2
  have key := logChange_joinTurn (z := fun u => regionChart W (pantsGlue P ρ W (.inl (S.seam 2 u))))
    (by fun_prop) (fun u => le_seamDist_inl W _)
    (h0 ▸ le_seamDist_inl_param W hρ (by simp) _) ?_
  · simp only [holeFun, regionChart_joinHomeo, key]
    intro h
    have : (2 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination -h
    simp [Real.pi_ne_zero] at this
  · rw [h1, (pantsGlue_eq_iff_exists P W hρ _ _).2 (.inr (.inl ⟨_, rfl, rfl⟩))]
    exact seamDist_inr_le W _

end Twist

/-- **The outer circles go as in the move `F`**, whatever the gluing patterns are. -/
theorem isFMoveOn_param {L : Type} [ModularFunctor.LabelSet L]
    {S : ∀ t : Fin 3, StandardSurface ((t : ℕ) + 1)} {n n' : Fin 3 → ℕ} {Q : QSurface S n}
    {Q' : QSurface S n'} {W W' : ExtendedSurface} {p : QGluing Q W} {p' : QGluing Q' W'}
    {a b : Fin (n 2)} {a' b' : Fin (n' 2)} {h : W.carrier ≃ₜ W'.carrier}
    (hF : p.IsFMoveOn L p' a b a' b' h) {k : Fin 3 ⊕ Fin 3} (h1 : k ≠ .inl 0) (h2 : k ≠ .inr 0)
    (t : stdPLCircle) : h (Sum.elim (p.piece ⟨2, a⟩) (p.piece ⟨2, b⟩)
        (k.map (fun j => (S 2).param ((S 2).numbering j) t)
          fun j => (S 2).param ((S 2).numbering j) t)) =
      Sum.elim (p'.piece ⟨2, a'⟩) (p'.piece ⟨2, b'⟩)
        ((fMoveCircle k).map (fun j => (S 2).param ((S 2).numbering j) t)
          fun j => (S 2).param ((S 2).numbering j) t) := by
  obtain ⟨-, -, -, F, f, hf, hcomp⟩ := hF
  obtain ⟨g, hg, hp⟩ := F.map_param
  have hiso : Isotopic f g :=
    (isotopyLaws.1 _ _).eqvGen_iff.1 (Quot.eqvGen_exact (hf.trans hg.symm))
  have : Finite (S 2).boundaryIndex := .of_equiv _ (S 2).numbering
  have := finite_boundaryIndex_glued F.target ((S 2).circle.symm 1)
  refine hcomp _ _ (.trans ?_ (hp k h1 h2 t))
  obtain ⟨i, hi⟩ := exists_incl_eq_param F.source (k.map (S 2).numbering (S 2).numbering)
    (fun h => h1 (by rcases k with k | k <;> simp_all))
    fun h => h2 (by rcases k with k | k <;> simp_all)
  have e := hi t
  rw [Sum.map_map] at e
  exact (congrArg f.toHomeomorph e).trans ((eq_of_isotopic_param hiso i t).trans
    (congrArg g.toHomeomorph e).symm)

variable {L : Type} [ModularFunctor.LabelSet L] {T : TwoPants stdPants} {ρ : Auto stdPants}
  {hρ : IsRot stdPants ρ} {W : StdS 4}

/-- Up to homotopy, a map of type `F` takes the seam `1` of the second pair of pants to the one that
crosses the joining circle. -/
theorem exists_logChange_isFMoveOn {a b : Fin 2} {h : W.Q.carrier ≃ₜ W.Q.carrier}
    (hF : (twoPantsQGluing T hρ W).IsFMoveOn L (twoPantsQGluing T hρ W) a b a b h) :
    ∃ S : stdPants.Q.Seams, ∀ f : W.Q.carrier → ℂ, Continuous f → (∀ x, f x ≠ 0) →
      logChange (fun u => f (h (pantsGlue stdPants ρ W (.inr (S.seam 1 u))))) =
        logChange (fun u => f (pantsGlue stdPants ρ W (.inl (S.seam 2 u)))) +
          logChange fun u => f (pantsGlue stdPants ρ W (.inr (S.seam 0 u))) := by
  obtain ⟨hab, -, -, F, k, hk, hcomp⟩ := hF
  obtain ⟨S, hS⟩ := exists_logChange_fMove F hk
  refine ⟨S, fun f hf hf0 => ?_⟩
  set q : stdPants.Q.carrier ⊕ stdPants.Q.carrier → W.Q.carrier :=
    Sum.elim ((twoPantsQGluing T hρ W).piece (pantsIndex a))
      ((twoPantsQGluing T hρ W).piece (pantsIndex b)) with hq
  have hp0 : ∀ x, (twoPantsQGluing T hρ W).piece (pantsIndex 0) x =
      pantsGlue stdPants ρ W (.inl x) := fun x => piece_twoPantsQGluing T hρ W (.inl x)
  have hp1 : ∀ x, (twoPantsQGluing T hρ W).piece (pantsIndex 1) x =
      pantsGlue stdPants ρ W (.inr x) := fun x => piece_twoPantsQGluing T hρ W (.inr x)
  obtain ⟨e, he⟩ : ∃ e : Bool, ∀ x, q (copySide e x) = pantsGlue stdPants ρ W (.inl x) ∧
      q (copySide (!e) x) = pantsGlue stdPants ρ W (.inr x) := by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨true, fun x => ⟨hp0 x, hp1 x⟩⟩
    · exact ⟨false, fun x => ⟨hp0 x, hp1 x⟩⟩
    · exact absurd rfl hab
  have hcirc : ∀ t, pantsGlue stdPants ρ W (.inl (stdPants.Q.param (stdPants.Q.numbering 0) t)) =
      pantsGlue stdPants ρ W (.inr (stdPants.Q.param (stdPants.Q.numbering 0)
        (stdPLCircle.reflect t))) := fun t =>
    (pantsGlue_eq_iff_exists stdPants W hρ _ _).2 (.inr (.inl ⟨t, rfl, rfl⟩))
  have hq' : ∀ t, q (.inl (stdPants.Q.param (stdPants.Q.numbering 0) t)) =
      q (.inr (stdPants.Q.param (stdPants.Q.numbering 0) (stdPLCircle.reflect t))) := fun t => by
    cases e
    · refine (he _).2.trans (.trans ?_ (he _).1.symm)
      rw [hcirc, stdPLCircle.reflect_reflect]
    · exact (he _).1.trans ((hcirc t).trans (he _).2.symm)
  have hcq : Continuous q := by
    have hl := (pantsGlue stdPants ρ W).continuous.comp continuous_inl
    have hr := (pantsGlue stdPants ρ W).continuous.comp continuous_inr
    cases e
    exacts [continuous_sum_dom.2 ⟨hr.congr fun x => (he x).2.symm, hl.congr fun x => (he x).1.symm⟩,
      continuous_sum_dom.2 ⟨hl.congr fun x => (he x).1.symm, hr.congr fun x => (he x).2.symm⟩]
  have : CompactSpace (stdPiece 2).carrier := (IsoLaws_h.2.2.2 _).1
  have : T2Space F.target.glued.toExtendedSurface.carrier := (IsoLaws_h.2.2.2 _).2
  have hquot : IsQuotientMap (⟨F.target.incl, continuous_incl _⟩ : C(_, _)) :=
    (continuous_incl F.target).isClosedMap.isQuotientMap (continuous_incl _) (surjective_incl _)
  obtain ⟨φ, hφ⟩ : ∃ φ : C(F.target.glued.toExtendedSurface.carrier, W.Q.carrier),
      ∀ z, φ (F.target.incl z) = q z := by
    have hwd : ∀ z z', F.target.incl z = F.target.incl z' → q z = q z' := fun z z' hz => by
      rcases (incl_eq_iff F.target z z').1 hz with - | t | t
      exacts [rfl, hq' t, (hq' t).symm]
    exact ⟨hquot.lift ⟨q, hcq⟩ hwd, fun z => DFunLike.congr_fun (hquot.lift_comp ⟨q, hcq⟩ hwd) z⟩
  have hk' : ∀ y, φ (k.toHomeomorph (F.source.incl y)) = h (q y) := fun y => by
    obtain ⟨z, hz⟩ := surjective_incl F.target (k.toHomeomorph (F.source.incl y))
    rw [← hz, hφ]
    exact (hcomp y z hz.symm).symm
  have key := hS e (f ∘ φ) (hf.comp φ.continuous) fun x => hf0 _
  simpa only [Function.comp_apply, hk', hφ, (he _).1, (he _).2] using key

variable {τ : Auto W} (hτ : IsRot W τ)

/-- A composite is applied from the left to the right. -/
theorem homeo_trans_apply {Y₁ Y₂ Y₃ : ExtendedSurface} (f : Homeo Y₁ Y₂) (g : Homeo Y₂ Y₃)
    (x : Y₁.carrier) : (f.trans g).toHomeomorph x = g.toHomeomorph (f.toHomeomorph x) := rfl

variable (hρ τ) in
/-- The twist is applied after the rotation. -/
theorem twistedRotation_apply (x : W.Q.carrier) :
    ((backRotation τ).trans (joinTwist W hρ)).toHomeomorph x =
      joinHomeo W ((backRotation τ).toHomeomorph x) :=
  homeo_trans_apply _ _ _

include hτ in
variable (hρ) in
/-- The twist does not change the values on the boundary circles. -/
theorem twistedRotation_param (k : Fin 4) (t : stdPLCircle) :
    ((backRotation τ).trans (joinTwist W hρ)).toHomeomorph (W.Q.param (W.Q.numbering k) t) =
      W.Q.param (W.Q.numbering ((finRotate 4).symm k)) t := by
  rw [homeo_trans_apply, backRotation_param hτ k t]
  exact joinHomeo_param (P := stdPants) (ρ := ρ) W hρ _ t

variable (L hρ) in
/-- The move `F`, followed by the Dehn twist about the joining circle. -/
def twistedRotationHom : (W.Q.labeled fun _ => (one : L)).Hom (W.Q.labeled fun _ => one) :=
  W.Q.labeledHom ⟨Quot.mk _ ((backRotation τ).trans (joinTwist W hρ)), 0⟩ (finRotate 4).symm
    ⟨_, rfl, twistedRotation_param hρ hτ⟩ fun _ => rfl

include T hρ hτ in
/-- The image of a seam under the rotation, for a system of seams that the rotation preserves. -/
theorem logChange_backRotation {S : stdPants.Q.Seams}
    (hS : ∀ j, range (S.seam j) = seamSet stdPants j) {f : W.Q.carrier → ℂ} (hf : Continuous f)
    (hf0 : ∀ x, f x ≠ 0) :
    logChange (fun u => f ((backRotation τ).toHomeomorph
        (pantsGlue stdPants ρ W (.inr (S.seam 1 u))))) =
      logChange (fun u => f (pantsGlue stdPants ρ W (.inl (S.seam 2 u)))) +
        logChange fun u => f (pantsGlue stdPants ρ W (.inr (S.seam 0 u))) := by
  let _ : ModularFunctor.LabelSet Unit := ⟨id, fun _ => rfl, (), rfl⟩
  have e := incl_pantsPairGluing (L := Unit) T hρ W () () () ()
  have key := logChange_seam S (G := pantsPairGluing (L := Unit) T hρ W () () () ())
    (G' := pantsPairGluing (L := Unit) T hρ W () () () ()) (h := (backRotation τ).toHomeomorph)
    (backRotation τ).toHomeomorph.continuous (fun k h1 h2 t => ?_) ?_ hf hf0 true
  · simp only [e] at key
    exact key
  · rw [e, e]
    exact backRotation_pantsGlue hρ hτ h1 h2 t
  · rw [seamSet_pantsPairGluing T hρ W () () () () hS]
    exact backRotation_image_iUnion_seamSet hτ

/-- **Not of type `F`**: the rotation followed by a Dehn twist about the joining circle, although it
has the same values on the boundary as the rotation. -/
theorem not_isTypeF_twistedRotationHom : ¬ Reconstruction.IsTypeF (twoPantsQGluing T hρ W)
    (twoPantsQGluing T hρ W) (twistedRotationHom L hρ hτ) := by
  rintro ⟨-, h, hh, a, b, -, hF⟩
  obtain ⟨S, hS⟩ := exists_logChange_isFMoveOn hF
  have h1 := hS (holeFun W) continuous_holeFun holeFun_ne_zero
  have hiso : Isotopic (Y₁ := W.Q.toExtendedSurface) (Y₂ := W.Q.toExtendedSurface) h
      ((backRotation τ).trans (joinTwist W hρ)) :=
    (isotopyLaws.1 _ _).eqvGen_iff.1 (Quot.eqvGen_exact hh)
  have hfin : Finite W.Q.boundaryIndex := .of_equiv _ W.Q.numbering
  have e0 : pantsGlue stdPants ρ W (.inr (S.seam 1 0)) = _ :=
    (congrArg (fun x => pantsGlue stdPants ρ W (.inr x)) (S.seam_zero 1)).trans
      (pantsGlue_param stdPants W hρ (.inr 1) (by simp) (by simp) _)
  have e1 : pantsGlue stdPants ρ W (.inr (S.seam 1 1)) = _ :=
    (congrArg (fun x => pantsGlue stdPants ρ W (.inr x)) (S.seam_one 1)).trans
      (pantsGlue_param stdPants W hρ (.inr 2) (by simp) (by simp) _)
  have h2 := logChange_of_isotopic hiso continuous_holeFun holeFun_ne_zero
    (γ := fun u => pantsGlue stdPants ρ W (.inr (S.seam 1 u)))
    ((pantsGlue stdPants ρ W).continuous.comp (continuous_inr.comp (S.seam 1).continuous)) e0 e1
  simp only [twistedRotation_apply] at h2
  have h4 : logChange (fun u => holeFun W (joinHomeo W ((backRotation τ).toHomeomorph
      (pantsGlue stdPants ρ W (.inr (S.seam 1 u)))))) =
      logChange (fun u => holeFun W (pantsGlue stdPants ρ W (.inl (S.seam 2 u)))) +
        logChange fun u => holeFun W (pantsGlue stdPants ρ W (.inr (S.seam 0 u))) := by
    rw [← h2]
    exact h1
  obtain ⟨S', -, hS'⟩ := seamsEx RealFacts_h KnGood_h CircLaws_h Raw.ModelCover_h 3 stdPants
    three_pos
  have h3 := logChange_backRotation (T := T) (hρ := hρ) hτ hS'
    (f := fun x => holeFun W (joinHomeo W x)) (continuous_holeFun.comp (joinHomeo W).continuous)
    fun x => holeFun_ne_zero _
  have key := logChange_eq_of_seams (P := stdPants) hρ (backRotation τ).toHomeomorph.continuous
    (backRotation_pantsGlue hρ hτ (k := .inr 1) (by simp) (by simp))
    (backRotation_pantsGlue hρ hτ (k := .inr 2) (by simp) (by simp)) (joinHomeo W).continuous
    (joinHomeo_pantsGlue_inr W)
    (fun s => joinHomeo_eq_self W (.inr (le_seamDist_inl_param W hρ (by simp) s)))
    continuous_holeFun holeFun_ne_zero h4 h3
  exact logChange_joinHomeo_ne hρ S' key

end ComplementaryLemmas
