/-
Whiskered turns generate the loops of embeddings of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Straightening
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Tame

/-!
# Loops of embeddings of planes and whiskered turns

A functor on the paths of embeddings of planes in a plane that kills every loop made by turning
one plane between two fixed embeddings does not tell apart tame paths with the same ends.  For
the loops of planted configurations this reduces to two kinds: the turn of a single disc, and the
full turn of two neighbours, which is a turn of a disc that contains both, up to the turns of each.

## Main results

* `FactorizationHomology.Bridge.map_eq_of_tame`
-/

universe u

open CategoryTheory Set Topology
open Canon Canon.HalfPlaneTuple
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {m : ℕ} {C : Type*} [Category C]

/-- The functor kills every loop that turns one plane between two fixed embeddings. -/
def KillsTurns (Φ : FundamentalGroupoid (planes.{u} m ⟶ planes.{u} 1) ⥤ C) : Prop :=
  ∀ (l : ℕ) (f : PlanesEmbedding m l) (i : Fin l) (g : PlanesEmbedding l 1),
    Kills Φ fun t => (whiskeredTurn f i g t).toHom

variable {Φ : FundamentalGroupoid (planes.{u} m ⟶ planes.{u} 1) ⥤ C}

theorem exists_kills_plant_iff {H : I → PlanesEmbedding m 1} (hH : IsTame H) (hloop : H 0 = H 1) :
    ∃ γ : I → FramedTuple m, Continuous γ ∧ γ 0 = γ 1 ∧
      (∀ t i, (γ t).1.1 i = complexMap (H t) i 0) ∧
      (Kills Φ (fun t => (H t).toHom) ↔
        Kills (FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ) γ) := by
  obtain ⟨γ, hγ, hγ01, hpts, -, hiff⟩ := exists_kills_iff_plant Φ (fun t => complexMap (H t))
    (fun t => isPlaneEmbedding_complexMap (H t)) (fun t => complexMap_ne (H t))
    hH.continuous_map (by rw [hloop]) hH.continuous_fderiv
  refine ⟨γ, hγ, hγ01, hpts, Iff.trans ?_ (hiff.trans (kills_comp_iff Φ _ hγ hγ01).symm)⟩
  simp only [ofComplex_complexMap]

theorem kills_framingTurn (hΦ : KillsTurns Φ) (z : PlaneTuple m) (i : Fin m) :
    Kills (FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ)
      fun t => withPoints z (framingTurn i t) := by
  have hone : ∀ (t : I) j, ((framingTurn i) t).1 j =
      if j = i then Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) else 1 := fun t j => by
    refine (expPath_apply 0 _ _ _ t j).trans ?_
    rcases eq_or_ne j i with rfl | h
    · simp [AffineMap.lineMap_apply_module]
      ring_nf
    · simp [h]
  have hnorm : ∀ t, plantRadius (withPoints z (framingTurn i t)) =
      plantRadius (withPoints z (oneFraming m)) := fun t => by
    simp only [withPoints, plantRadius, ContinuousMap.coe_mk]
    congr 3
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hone]
    split_ifs
    · rw [Complex.norm_exp_ofReal_mul_I]
      simp [oneFraming]
    · simp [oneFraming]
  set c₁ := withPoints z (oneFraming m)
  refine (kills_comp_iff Φ _ ((withPoints z).continuous.comp (framingTurn i).continuous)
    (by simp)).2 ((hΦ m (PlanesEmbedding.refl m) i
      (ofComplex (plantMap c₁) (isPlaneEmbedding_plantMap c₁) (plantMap_ne c₁))).congr fun t => ?_)
  rw [plantHom_apply]
  refine congrArg PlanesEmbedding.toHom (PlanesEmbedding.ext' ?_ ?_)
  · exact funext fun _ => Subsingleton.elim _ _
  · funext j p
    have e : ∀ f : PlanesEmbedding m 1,
        f.map j p = planeCoords (complexMap f j (planeCoords.symm p)) := fun f => by
      simp [complexMap]
    rw [e, e, complexMap_whiskeredTurn, complexMap_ofComplex, complexMap_ofComplex]
    congr 1
    have hr : complexMap (PlanesEmbedding.refl m) j (planeCoords.symm p) = planeCoords.symm p := by
      simp [complexMap, PlanesEmbedding.refl]
    rw [hr, show (PlanesEmbedding.refl m).index j = j from rfl]
    simp only [plantMap]
    rw [squeeze_one_mul (by split_ifs <;> simp [Complex.norm_exp])]
    show z.1 j + (oneFraming m).1 j * _ = z.1 j + ((framingTurn i) t).1 j *
      (plantRadius (withPoints z (framingTurn i t)) • _)
    rw [hnorm t]
    rw [hone]
    simp [oneFraming, Complex.real_smul]
    ring_nf

theorem map_framings_eq (hΦ : KillsTurns Φ) (z : PlaneTuple m)
    {x y : FundamentalGroupoid (Framing m)} (f g : x ⟶ y) :
    (FundamentalGroupoid.map (withPoints z) ⋙ FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ).map f =
      (FundamentalGroupoid.map (withPoints z) ⋙ FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ).map
        g :=
  map_eq_of_framingTurns _ (fun i => kills_framingTurn hΦ z i _
    ((framingTurn i).map (withPoints z).continuous) fun _ => rfl) f g

/-- Only the points of a loop of framed tuples matter. -/
theorem kills_withFraming (hΦ : KillsTurns Φ) {γ : I → FramedTuple m} (hγ : Continuous γ)
    (hloop : γ 0 = γ 1) (h : Kills (FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ) γ) :
    Kills (FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ)
      fun t => ((γ t).1, oneFraming m) := by
  set F := FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ
  let P : Path (γ 0).1 (γ 0).1 :=
    ⟨⟨fun t => (γ t).1, continuous_fst.comp hγ⟩, rfl, (congrArg Prod.fst hloop).symm⟩
  let Q : Path (γ 0).2 (γ 0).2 :=
    ⟨⟨fun t => (γ t).2, continuous_snd.comp hγ⟩, rfl, (congrArg Prod.snd hloop).symm⟩
  have hQ : F.map (pathClass (Q.map (withPoints (γ 0).1).continuous)) = 𝟙 _ :=
    (map_framings_eq hΦ (γ 0).1 (pathClass Q) (𝟙 _)).trans (CategoryTheory.Functor.map_id _ _)
  have hP : F.map (pathClass (P.map (withFraming (γ 0).2).continuous)) = 𝟙 _ := by
    have h1 := h _ (P.prod Q) fun _ => rfl
    have h2 := ((F.map_comp _ _).symm.trans
      (congrArg F.map (pathClass_prod P Q).1).symm).trans h1
    exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hQ.symm)).trans h2
  let w : Path (γ 0).2 (oneFraming m) :=
    expPath (fun i => Complex.log ((γ 0).2.1 i)) 0 (fun i => Complex.exp_log ((γ 0).2.2 i))
      fun i => by simp [oneFraming]
  refine ((kills_iff_of_homotopy F (fun x => ((γ x.1).1, w x.2))
    ((continuous_fst.comp (hγ.comp continuous_fst)).prodMk (w.continuous.comp continuous_snd))
    fun s => Prod.ext (congrArg Prod.fst hloop :) rfl).1 ?_).congr fun t => by simp
  exact (kills_of_pathClass hP).congr fun t => Prod.ext rfl w.source.symm

section Neighbours

variable (ν : Equiv.Perm (Fin m)) (j j' : Fin m)

/-- The centre of the two neighbours in a standard tuple. -/
def pairCentre (j : Fin m) : ℂ :=
  (j : ℕ) + 1 / 2 + Complex.I

/-- The maps that put the two neighbours into one plane. -/
def mergeMap (i : Fin m) : ℂ → ℂ :=
  if i = ν j then fun z => -1 + (1 / 2 : ℝ) • squeeze 1 z
  else if i = ν j' then fun z => 1 + (1 / 2 : ℝ) • squeeze 1 z else id

/-- The plane into which a plane goes when two neighbours share one. -/
def mergeIndex (i : Fin m) : Fin m :=
  if i = ν j' then ν j else i

theorem isPlaneEmbedding_mergeMap (i : Fin m) : IsPlaneEmbedding (mergeMap ν j j' i) := by
  have h := (isPlaneEmbedding_real_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)).comp
    isPlaneEmbedding_squeeze_one
  unfold mergeMap
  split_ifs
  exacts [h.const_add _, h.const_add _, isPlaneEmbedding_id]

theorem mergeMap_ne (i i' : Fin m) (hi : i < i') (e : mergeIndex ν j j' i = ν j)
    (e' : mergeIndex ν j j' i' = ν j) (z w : ℂ) : mergeMap ν j j' i z ≠ mergeMap ν j j' i' w := by
  have hb : ∀ x : ℂ, |((1 / 2 : ℝ) • squeeze 1 x).re| ≤ 1 / 2 := fun x => by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_smul]
    norm_num
    linarith [norm_squeeze_one_lt x]
  have key : ∀ x y : ℂ, -1 + (1 / 2 : ℝ) • squeeze 1 x ≠ 1 + (1 / 2 : ℝ) • squeeze 1 y :=
    fun x y h => by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.neg_re, Complex.one_re] at this
      linarith [abs_le.1 (hb x), abs_le.1 (hb y)]
  unfold mergeIndex at e e'
  unfold mergeMap
  intro h
  split_ifs at e e' h <;> first
    | exact key _ _ h
    | exact key _ _ h.symm
    | (subst_vars; exact absurd hi (lt_irrefl _))
    | simp_all

/-- Two neighbours put into one plane. -/
def mergeEmbedding : PlanesEmbedding m m where
  index := mergeIndex ν j j'
  map i := planeCoords ∘ mergeMap ν j j' i ∘ planeCoords.symm
  smooth i := planeCoords.contDiff.comp
    ((isPlaneEmbedding_mergeMap ν j j' i).contDiff.comp planeCoords.symm.contDiff)
  injective i := planeCoords.injective.comp
    ((isPlaneEmbedding_mergeMap ν j j' i).injective.comp planeCoords.symm.injective)
  positive i p := by
    rw [det_fderiv_conj p (isPlaneEmbedding_mergeMap ν j j' i).differentiable]
    exact (isPlaneEmbedding_mergeMap ν j j' i).det_pos _
  apart i i' hi hii' p q h := by
    have e : mergeIndex ν j j' i = ν j := by
      have := hi.ne
      simp only [mergeIndex] at hii' ⊢
      split_ifs at hii' ⊢ <;> simp_all
    exact mergeMap_ne ν j j' i i' hi e (hii' ▸ e) _ _ (planeCoords.injective h)

/-- The centres of the discs of `hostMap`. -/
def hostCentre (i : Fin m) : ℂ :=
  if i = ν j then pairCentre j
  else if i = ν j' then pairCentre j + 2 * Complex.I else (standard ν).1 i

/-- The radii of the discs of `hostMap`. -/
def hostRadius (i : Fin m) : ℝ :=
  if i = ν j then √2 / 2 else 1 / 4

/-- A disc around two neighbours and small discs at the other points. -/
def hostMap (i : Fin m) (z : ℂ) : ℂ :=
  hostCentre ν j j' i + hostRadius ν j i • squeeze 1 z

theorem hostRadius_pos (i : Fin m) : 0 < hostRadius ν j i := by
  unfold hostRadius
  split_ifs <;> positivity

theorem isPlaneEmbedding_hostMap (i : Fin m) : IsPlaneEmbedding (hostMap ν j j' i) :=
  ((isPlaneEmbedding_real_smul (hostRadius_pos ν j i).ne').comp
    isPlaneEmbedding_squeeze_one).const_add _

variable {j j'}

theorem hostCentre_far (hj : (j' : ℕ) = j + 1) {i i' : Fin m} (h : i ≠ i') :
    hostRadius ν j i + hostRadius ν j i' ≤ ‖hostCentre ν j j' i - hostCentre ν j j' i'‖ := by
  have hs : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left] <;> norm_num
  -- a point other than the neighbours is far from their centre and from other points
  have hnat : ∀ {a b : ℕ}, a ≠ b → (1 : ℝ) ≤ |(a : ℝ) - b| := fun {a b} hab => by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  have hpair : ∀ a : Fin m, a ≠ ν j → a ≠ ν j' →
      3 / 2 ≤ |((standard ν).1 a).re - (pairCentre j).re| := fun a ha ha' => by
    have h1 : (ν.symm a : ℕ) ≠ j := fun e => ha (by
      rw [← Fin.ext e, Equiv.apply_symm_apply])
    have h2 : (ν.symm a : ℕ) ≠ j + 1 := fun e => ha' (by
      rw [← Fin.ext (e.trans hj.symm), Equiv.apply_symm_apply])
    simp [standard, pairCentre]
    rcases Nat.lt_or_gt_of_ne h1 with h | h
    · have : ((ν.symm a : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have : ((j : ℕ) : ℝ) + 2 ≤ (ν.symm a : ℕ) := by
        exact_mod_cast (show (j : ℕ) + 2 ≤ (ν.symm a : ℕ) by omega)
      exact le_trans (by linarith) (le_abs_self _)
  have hre : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
  have him : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hne : ν j' ≠ ν j := ν.injective.ne fun e => by simp [e] at hj
  have hj₁ : hostCentre ν j j' (ν j) = pairCentre j ∧ hostRadius ν j (ν j) = √2 / 2 := by
    simp [hostCentre, hostRadius]
  have hj₂ : hostCentre ν j j' (ν j') = pairCentre j + 2 * Complex.I ∧
      hostRadius ν j (ν j') = 1 / 4 := by simp [hostCentre, hostRadius, hne]
  have hrest : ∀ a, a ≠ ν j → a ≠ ν j' →
      hostCentre ν j j' a = (standard ν).1 a ∧ hostRadius ν j a = 1 / 4 := fun a ha ha' => by
    simp [hostCentre, hostRadius, ha, ha']
  -- the three kinds of pairs
  have h12 : 2 ≤ ‖hostCentre ν j j' (ν j) - hostCentre ν j j' (ν j')‖ := by
    rw [hj₁.1, hj₂.1, norm_sub_rev, add_sub_cancel_left]
    simp
  have h13 : ∀ a, a ≠ ν j → a ≠ ν j' →
      3 / 2 ≤ ‖hostCentre ν j j' a - hostCentre ν j j' (ν j)‖ ∧
        3 / 2 ≤ ‖hostCentre ν j j' a - hostCentre ν j j' (ν j')‖ := fun a ha ha' => by
    rw [(hrest a ha ha').1, hj₁.1, hj₂.1]
    exact ⟨(hpair a ha ha').trans ((Complex.sub_re _ _).symm ▸ hre _),
      (hpair a ha ha').trans ((by simp : (((standard ν).1 a).re - (pairCentre j).re) =
        ((standard ν).1 a - (pairCentre j + 2 * Complex.I)).re) ▸ hre _)⟩
  rcases eq_or_ne i (ν j) with rfl | ha
  · rcases eq_or_ne i' (ν j') with rfl | hb'
    · rw [hj₁.2, hj₂.2]
      linarith
    · rw [hj₁.2, (hrest i' h.symm hb').2, norm_sub_rev]
      linarith [(h13 i' h.symm hb').1]
  rcases eq_or_ne i (ν j') with rfl | ha'
  · rcases eq_or_ne i' (ν j) with rfl | hb
    · rw [hj₁.2, hj₂.2, norm_sub_rev]
      linarith
    · rw [(hrest i' hb h.symm).2, hj₂.2, norm_sub_rev]
      linarith [(h13 i' hb h.symm).2]
  rw [(hrest i ha ha').2]
  rcases eq_or_ne i' (ν j) with rfl | hb
  · rw [hj₁.2]
    linarith [(h13 i ha ha').1]
  rcases eq_or_ne i' (ν j') with rfl | hb'
  · rw [hj₂.2]
    linarith [(h13 i ha ha').2]
  · rw [(hrest i' hb hb').2, (hrest i ha ha').1, (hrest i' hb hb').1]
    refine le_trans ?_ (hre _)
    simp only [standard, Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.I_re, add_zero]
    linarith [hnat (fun e => h (ν.symm.injective (Fin.ext e)))]

theorem hostMap_ne (hj : (j' : ℕ) = j + 1) (i i' : Fin m) (hi : i < i') (z w : ℂ) :
    hostMap ν j j' i z ≠ hostMap ν j j' i' w := fun e => by
  have h1 : hostCentre ν j j' i - hostCentre ν j j' i' =
      hostRadius ν j i' • squeeze 1 w - hostRadius ν j i • squeeze 1 z := by
    simp only [hostMap] at e
    linear_combination e
  have h2 := h1 ▸ hostCentre_far ν hj hi.ne
  have h3 := (h2.trans (norm_sub_le _ _))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hostRadius_pos ν j i).le,
    Real.norm_of_nonneg (hostRadius_pos ν j i').le] at h3
  nlinarith [mul_lt_mul_of_pos_left (norm_squeeze_one_lt z) (hostRadius_pos ν j i),
    mul_lt_mul_of_pos_left (norm_squeeze_one_lt w) (hostRadius_pos ν j i')]

theorem complexMap_pairTurn (hj : (j' : ℕ) = j + 1) (t : I) (i : Fin m) :
    complexMap (whiskeredTurn (mergeEmbedding ν j j') (ν j)
      (ofComplex (hostMap ν j j') (isPlaneEmbedding_hostMap ν j j') (hostMap_ne ν hj)) t) i 0 =
      if ν.symm i = j then pairCentre j - Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) / 2
      else if ν.symm i = j' then
        pairCentre j + Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) / 2
      else (standard ν).1 i := by
  have hne : ν j' ≠ ν j := ν.injective.ne fun e => by simp [e] at hj
  set w := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
  have hs : ∀ v : ℂ, ‖v‖ = 1 → (√2 / 2 : ℝ) • squeeze 1 v = v / 2 := fun v hv => by
    have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
    simp [squeeze, hv, Complex.real_smul]
    norm_num
    field_simp
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hf : complexMap (mergeEmbedding ν j j') i 0 = mergeMap ν j j' i 0 := by
    simp [complexMap, mergeEmbedding]
  rw [complexMap_whiskeredTurn, complexMap_ofComplex, hf]
  simp only [ν.symm_apply_eq]
  show hostMap ν j j' (mergeIndex ν j j' i)
    ((if mergeIndex ν j j' i = ν j then w else 1) * mergeMap ν j j' i 0) = _
  have hg : ∀ v, hostMap ν j j' (ν j) v = pairCentre j + (√2 / 2 : ℝ) • squeeze 1 v := fun v => by
    simp [hostMap, hostCentre, hostRadius]
  rcases eq_or_ne i (ν j) with rfl | h1
  · rw [show mergeIndex ν j j' (ν j) = ν j by simp [mergeIndex, hne.symm], if_pos rfl, if_pos rfl,
      show mergeMap ν j j' (ν j) 0 = -1 by simp [mergeMap], mul_neg_one, hg,
      hs (-w) (by simp [hw])]
    ring
  rcases eq_or_ne i (ν j') with rfl | h2
  · rw [show mergeIndex ν j j' (ν j') = ν j by simp [mergeIndex], if_pos rfl, if_neg h1, if_pos rfl,
      show mergeMap ν j j' (ν j') 0 = 1 by simp [mergeMap, hne], mul_one, hg, hs w hw]
  · simp [mergeIndex, mergeMap, hostMap, hostCentre, hostRadius, h1, h2]

end Neighbours

theorem kills_fullTurn (hΦ : KillsTurns Φ) (ν : Equiv.Perm (Fin m)) {j j' : Fin m}
    (hj : (j' : ℕ) = j + 1) :
    Kills (FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ) fun t => (planeInclusion m
      (((halfTurn ν j j' hj).trans ((halfTurn (ν * Equiv.swap j j') j j' hj).cast rfl
        (by simp [mul_assoc] : standard ν = standard _))) t), oneFraming m) := by
  set g := ofComplex (hostMap ν j j') (isPlaneEmbedding_hostMap ν j j') (hostMap_ne ν hj)
  obtain ⟨γ, hγ, hγ01, hpts, hiff⟩ := exists_kills_plant_iff (Φ := Φ)
    (isTame_whiskeredTurn (mergeEmbedding ν j j') (ν j) g) (whiskeredTurn_zero _ _ _)
  refine (kills_withFraming hΦ hγ hγ01 (hiff.1 (hΦ m _ _ g))).congr fun t =>
    Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
  show (γ t).1.1 i = ((Path.trans _ _) t : HalfPlaneTuple m).1 i
  rw [hpts, complexMap_pairTurn ν hj, Path.trans_apply]
  have hne : j ≠ j' := fun e => by simp [e] at hj
  have hsym : ∀ a, (ν * Equiv.swap j j').symm a = Equiv.swap j j' (ν.symm a) := fun a => by
    simp [Equiv.Perm.mul_def]
  have hstd : ∀ a, (standard ν).1 a = ((ν.symm a : ℕ) : ℂ) + Complex.I := fun _ => rfl
  have hπ : ∀ X : ℂ, Complex.exp (-(Complex.I * Real.pi) + X) = -Complex.exp X := fun X => by
    rw [Complex.exp_add, Complex.exp_neg, mul_comm Complex.I, Complex.exp_pi_mul_I]
    ring
  split_ifs with h1 h2 h3 <;>
    simp [halfTurn, halfTurnPoint, halfTurnOffset, pairCentre, Equiv.swap_apply_def,
      hne.symm, *] <;>
    ring_nf <;> rw [hπ] <;> ring

theorem kills_plant (hΦ : KillsTurns Φ) (γ : I → FramedTuple m) :
    Kills (FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ) γ := fun a p _ => by
  set F := FundamentalGroupoid.map (plantHom.{u} m) ⋙ Φ
  refine (map_eq_of_turns F (fun ν j j' hj => ?_) (fun i => ?_) (pathClass p) (𝟙 _)).trans
    (F.map_id _)
  · exact ((FundamentalGroupoid.map (planeInclusion m) ⋙
      FundamentalGroupoid.map (withFraming (oneFraming m)) ⋙ F).map_comp _ _).symm.trans
        (kills_fullTurn hΦ ν hj _ (((_ : Path (standard ν) (standard ν)).map
          (planeInclusion m).continuous).map (withFraming (oneFraming m)).continuous) fun _ => rfl)
  · exact kills_framingTurn hΦ _ i _ ((framingTurn i).map (withPoints _).continuous) fun _ => rfl

/-- A tame loop is killed. -/
theorem kills_of_tame (hΦ : KillsTurns Φ) {H : I → PlanesEmbedding m 1} (hH : IsTame H)
    (hloop : H 0 = H 1) : Kills Φ fun t => (H t).toHom := by
  obtain ⟨γ, -, -, -, hiff⟩ := exists_kills_plant_iff (Φ := Φ) hH hloop
  exact hiff.2 (kills_plant hΦ γ)

/-- If the tame loops within a class of embeddings are killed, two tame paths within it with the
same ends have the same image. -/
theorem map_eq_of_kills {S : PlanesEmbedding m 1 → Prop}
    (hS : ∀ H : I → PlanesEmbedding m 1, IsTame H → H 0 = H 1 → (∀ t, S (H t)) →
      Kills Φ fun t => (H t).toHom)
    {a b : planes.{u} m ⟶ planes.{u} 1} (p q : Path a b) {P Q : I → PlanesEmbedding m 1}
    (hP : IsTame P) (hQ : IsTame Q) (hPS : ∀ t, S (P t)) (hQS : ∀ t, S (Q t))
    (hp : ∀ t, p t = (P t).toHom) (hq : ∀ t, q t = (Q t).toHom) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) :
    Φ.map (pathClass p) = Φ.map (pathClass q) := by
  let R : I → PlanesEmbedding m 1 := fun t =>
    if (t : ℝ) ≤ 1 / 2 then P (projIcc 0 1 zero_le_one (2 * t))
    else Q (projIcc 0 1 zero_le_one (2 - 2 * t))
  have hφ : Continuous fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t) :=
    continuous_projIcc.comp (by fun_prop)
  have hψ : Continuous fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * t) :=
    continuous_projIcc.comp (by fun_prop)
  have hP' := hP.comp_right hφ
  have hQ' := hQ.comp_right hψ
  have hmid : ∀ x : I, (x : ℝ) = 1 / 2 →
      P (projIcc 0 1 zero_le_one (2 * x)) = Q (projIcc 0 1 zero_le_one (2 - 2 * x)) := fun x hx => by
    rw [hx]
    norm_num
    exact h1
  have hc : Continuous fun q : I × ℂ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hR : IsTame R := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun i => ?_, fun i => ?_⟩
    · refine ((hP'.continuous_map i).if_le (hQ'.continuous_map i) hc continuous_const
        fun x hx => by rw [hmid _ hx]).congr fun x => ?_
      simp only [R]
      split_ifs <;> rfl
    · refine ((hP'.continuous_fderiv i).if_le (hQ'.continuous_fderiv i) hc continuous_const
        fun x hx => by rw [hmid _ hx]).congr fun x => ?_
      simp only [R]
      split_ifs <;> rfl
  have hRS : ∀ t, S (R t) := fun t => by
    simp only [R]
    split_ifs
    exacts [hPS _, hQS _]
  have h := hS R hR (by norm_num [R]; exact h0) hRS _ (p.trans q.symm) fun t => by
    rw [Path.trans_apply]
    simp only [R]
    split_ifs with ht
    · rw [hp, projIcc_of_mem]
    · rw [Path.symm_apply]
      show q (unitInterval.symm _) = _
      rw [hq, projIcc_of_mem _ (⟨by linarith [t.2.2], by linarith⟩ : (2 - 2 * (t : ℝ)) ∈ Icc (0 : ℝ) 1)]
      congr 2
      exact Subtype.ext (by simp [unitInterval.coe_symm_eq]; ring)
  rw [pathClass_trans, Φ.map_comp, pathClass_symm, Groupoid.inv_eq_inv, Functor.map_inv,
    IsIso.comp_inv_eq, Category.id_comp] at h
  exact h

/-- Two tame paths with the same ends have the same image. -/
theorem map_eq_of_tame (hΦ : KillsTurns Φ) {a b : planes.{u} m ⟶ planes.{u} 1} (p q : Path a b)
    {P Q : I → PlanesEmbedding m 1} (hP : IsTame P) (hQ : IsTame Q)
    (hp : ∀ t, p t = (P t).toHom) (hq : ∀ t, q t = (Q t).toHom) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) :
    Φ.map (pathClass p) = Φ.map (pathClass q) :=
  map_eq_of_kills (S := fun _ => True) (fun _ hH hloop _ => kills_of_tame hΦ hH hloop) p q hP hQ
    (fun _ => trivial) (fun _ => trivial) hp hq h0 h1

end FactorizationHomology.Bridge

end
