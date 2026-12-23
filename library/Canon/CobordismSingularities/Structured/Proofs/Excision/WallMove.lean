import Canon.CobordismSingularities.Reduction.Proofs.StratumPath
import Canon.CobordismSingularities.Structured.Bord

/-!
# Identifications of walls moved along paths of coordinates

An affine map of `ℝ^∞` for each time, injective and given in finitely many coordinates by a
smooth family of affine maps, moves the identification of a wall to one: the points and vectors of
the stratum and of the wall move, those of the link stay.  It needs to match the coordinates of the
stratum and the radial coordinate of the wall.

## Main definitions

* `CobordismSingularities.Structured.Excision.IsCoordPath P P₀`: such maps with their linear parts.
* `CobordismSingularities.Structured.Excision.pathSource`, `pathWall`: the moved sources and
  graphs.
* `CobordismSingularities.Structured.Excision.IsWallPath k k' i P P₀`: the coordinates match.

## Main results

* `isCoordPath_enumPath`, `isCoordPath_topTail`: the paths along enumerations.
* `isWallMap_path`: identifications of walls are moved to identifications.
* `coneGraph_path`, `IsNested.path`: the paths respect the products with cones and the corners.
-/

open CategoryTheory Set Bundle HigherBord
open CobordismSingularities.Reduction (moveTriple enumCLM enumOffset enumDim contDiff_enumCLM
  contDiff_enumOffset extendZero_enumCLM extendZero_enumCLM_add pad
  extendMap extendMap_injective extendMap_pad contDiff_extendMap contDiff_inverse_of_injective
  topTail enumPath)
open CobordismSingularities.Collar (bulkCoord)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k k' l : ℕ}

/-- Affine maps of `ℝ^∞`, one for each time, with their linear parts: injective, continuous, and
in finitely many coordinates a smooth family. -/
structure IsCoordPath (P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ) : Prop where
  linear : ∀ t, ∃ L : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ, ∀ v, P₀ t v = L v
  injective : ∀ t, Function.Injective (P t)
  injective_linear : ∀ t, Function.Injective (P₀ t)
  continuous : Continuous fun q : ℝ × (ℕ → ℝ) => P q.1 q.2
  continuous_linear : Continuous fun q : ℝ × (ℕ → ℝ) => P₀ q.1 q.2
  finite : ∀ r, ∃ (R : ℕ) (A : ℝ → (Fin r → ℝ) →L[ℝ] Fin R → ℝ) (b : ℝ → Fin R → ℝ),
    ContDiff ℝ ∞ A ∧ Continuous b ∧
      (∀ t v, extendZero R (A t v + b t) = P t (extendZero r v)) ∧
      ∀ t v, extendZero R (A t v) = P₀ t (extendZero r v)

/-- A continuous left inverse in `ℝ^∞` of a smooth family of injective linear maps. -/
theorem exists_linear_leftInverse {r R : ℕ} {A : ℝ → (Fin r → ℝ) →L[ℝ] Fin R → ℝ}
    (hA : ContDiff ℝ ∞ A) (hinj : ∀ t, Function.Injective (A t)) :
    ∃ inv : ℝ → (Fin R → ℝ) → ℕ → ℝ, Continuous (fun q : ℝ × (Fin R → ℝ) => inv q.1 q.2) ∧
      ∀ t v, inv t (A t v) = extendZero r v := by
  have hi : Continuous fun t => (extendMap (A t)).inverse :=
    (contDiff_inverse_of_injective (contDiff_extendMap hA) fun t =>
      extendMap_injective (hinj t)).continuous
  refine ⟨fun t y => extendZero r fun a =>
    (extendMap (A t)).inverse (pad R (r + R) y) (Fin.castAdd R a), ?_, fun t v => ?_⟩
  · have hE : Continuous (extendZero r) := continuous_pi fun p => by
      unfold extendZero
      split_ifs
      exacts [continuous_apply _, continuous_const]
    exact hE.comp (continuous_pi fun a => (continuous_apply (Fin.castAdd R a)).comp
      ((hi.comp continuous_fst).clm_apply ((pad R (r + R)).continuous.comp continuous_snd)))
  · let e := (LinearEquiv.ofInjectiveEndo (extendMap (A t)).toLinearMap
      (extendMap_injective (hinj t))).toContinuousLinearEquiv
    have he : extendMap (A t) = (e : (Fin (r + R) → ℝ) →L[ℝ] Fin (r + R) → ℝ) := rfl
    have h : (extendMap (A t)).inverse (pad R (r + R) (A t v)) = pad r (r + R) v := by
      rw [← extendMap_pad, he, ContinuousLinearMap.inverse_equiv]
      exact e.symm_apply_apply _
    refine congrArg _ (funext fun a => ?_)
    rw [h]
    simp [pad]

/-- On the sequences of a given finite length such maps have continuous left inverses. -/
theorem IsCoordPath.exists_leftInverse {P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ} (hP : IsCoordPath P P₀)
    (r : ℕ) : ∃ g g₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ,
      Continuous (fun q : ℝ × (ℕ → ℝ) => g q.1 q.2) ∧
      Continuous (fun q : ℝ × (ℕ → ℝ) => g₀ q.1 q.2) ∧
      (∀ t v, g t (P t (extendZero r v)) = extendZero r v) ∧
      ∀ t v, g₀ t (P₀ t (extendZero r v)) = extendZero r v := by
  obtain ⟨R, A, b, hA, hb, hAb, hA₀⟩ := hP.finite r
  have hinj : ∀ t, Function.Injective (A t) := fun t v w h =>
    extendZero_injective r (hP.injective_linear t (by rw [← hA₀, ← hA₀, h]))
  obtain ⟨inv, hinv, key⟩ := exists_linear_leftInverse hA hinj
  have hres : Continuous fun y : ℕ → ℝ => fun i : Fin R => y i :=
    continuous_pi fun i => continuous_apply _
  have hres' : ∀ v : Fin R → ℝ, (fun i : Fin R => extendZero R v i) = v := fun v =>
    funext fun i => by simp [extendZero]
  refine ⟨fun t y => inv t ((fun i : Fin R => y i) - b t), fun t y => inv t fun i => y i,
    hinv.comp (continuous_fst.prodMk ((hres.comp continuous_snd).sub (hb.comp continuous_fst))),
    hinv.comp (continuous_fst.prodMk (hres.comp continuous_snd)), fun t v => ?_, fun t v => ?_⟩
  · show inv t ((fun i : Fin R => P t (extendZero r v) i) - b t) = _
    rw [← hAb, hres', add_sub_cancel_right, key]
  · show inv t (fun i : Fin R => P₀ t (extendZero r v) i) = _
    rw [← hA₀, hres', key]

/-- The path to the shift along an increasing enumeration is a path of coordinates. -/
theorem isCoordPath_enumPath {e : ℕ → ℕ} (he : StrictMono e) (c : ℝ) :
    IsCoordPath (fun t => enumPath e t c) fun t => enumPath e t 0 where
  linear t := ⟨{
      toFun := enumPath e t 0
      map_add' := Reduction.enumPath_add he.injective t 0
      map_smul' := Reduction.enumPath_smul he.injective t }, fun _ => rfl⟩
  injective t := Reduction.enumPath_injective he.injective t c
  injective_linear t := Reduction.enumPath_injective he.injective t 0
  continuous := by
    refine continuous_pi fun j => ?_
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      cases i with
      | zero => simp only [Reduction.enumPath_apply_zero he.injective]; fun_prop
      | succ i => simp only [Reduction.enumPath_apply_succ he.injective]; fun_prop
    · rw [not_exists] at hj
      simp only [Reduction.enumPath_apply_of_notMem hj]
      fun_prop
  continuous_linear := by
    refine continuous_pi fun j => ?_
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      cases i with
      | zero => simp only [Reduction.enumPath_apply_zero he.injective]; fun_prop
      | succ i => simp only [Reduction.enumPath_apply_succ he.injective]; fun_prop
    · rw [not_exists] at hj
      simp only [Reduction.enumPath_apply_of_notMem hj]
      fun_prop
  finite r := ⟨enumDim e r, fun t => enumCLM e he.injective r _ t,
    fun t => enumOffset e _ t c, contDiff_enumCLM he.injective r _,
    (contDiff_enumOffset e _ c).continuous,
    fun t v => extendZero_enumCLM_add he le_rfl t c v, fun t v => extendZero_enumCLM he le_rfl t v⟩

/-- The end of the path of length `k + 1` with its first coordinate forgotten is a path of
coordinates, constant in the time. -/
theorem isCoordPath_topTail (k : ℕ) (c : ℝ) :
    IsCoordPath (fun _ => topTail k c) fun _ => topTail k 0 := by
  have he := Reduction.strictMono_bulkCoord k
  have h := isCoordPath_enumPath he c
  have hshift : ∀ (a : ℝ) v, shiftInf a (topTail k a v) = enumPath (bulkCoord k) 1 a v :=
    fun a v => by rw [Reduction.enumPath_one, Reduction.enumShift_bulkCoord]
  have htail : ∀ (a : ℝ) v, topTail k a v = fun p => enumPath (bulkCoord k) 1 a v (p + 1) :=
    fun a v => by rw [← hshift]; rfl
  have htc : Continuous fun v : ℕ → ℝ => fun p => v (p + 1) :=
    continuous_pi fun p => continuous_apply (p + 1)
  refine ⟨fun _ => ?_, fun _ v w e => h.injective 1 ?_, fun _ v w e => h.injective_linear 1 ?_,
    ?_, ?_, fun r => ?_⟩
  · obtain ⟨L, hL⟩ := h.linear 1
    exact ⟨LinearMap.pi fun p => (LinearMap.proj (p + 1)).comp L, fun v => by
      rw [htail]
      exact funext fun p => congrFun (hL v) (p + 1)⟩
  · simp only [← hshift]; exact congrArg (shiftInf c) e
  · simp only [← hshift]; exact congrArg (shiftInf 0) e
  · simp only [htail]
    exact htc.comp (h.continuous.comp (continuous_const.prodMk continuous_snd))
  · simp only [htail]
    exact htc.comp (h.continuous_linear.comp (continuous_const.prodMk continuous_snd))
  · obtain ⟨R, A, b, -, -, hAb, hA⟩ := h.finite r
    let T : (Fin R → ℝ) →L[ℝ] Fin R → ℝ := ContinuousLinearMap.pi fun p =>
      if hp : (p : ℕ) + 1 < R then ContinuousLinearMap.proj ⟨p + 1, hp⟩ else 0
    have hT : ∀ x, extendZero R (T x) = fun p => extendZero R x (p + 1) := fun x =>
      funext fun p => by
      by_cases hp : p < R
      · by_cases hp' : p + 1 < R <;> simp [extendZero, T, hp, hp']
      · simp [extendZero, hp, show ¬ p + 1 < R by omega]
    exact ⟨R, fun _ => T.comp (A 1), fun _ => T (b 1), contDiff_const, continuous_const,
      fun _ v => by
        show extendZero R (T (A 1 v) + T (b 1)) = _
        rw [← map_add, hT, hAb, htail],
      fun _ v => by
        show extendZero R (T (A 1 v)) = _
        rw [hT, hA, htail]⟩

/-- The time of the weights at the parameter of a point. -/
abbrev pathTime (w : Fin (l + 1) → ℝ) (x : TotalInf n l) : ℝ := ExtSimplex.stepTime w x.2.2

/-- The source of an identification of a wall with the stratum moved along a path. -/
def pathSource (P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ) (w : Fin (l + 1) → ℝ)
    (p : FamilyVector n l × PointVector) : FamilyVector n l × PointVector :=
  (((P (pathTime w p.1.1) p.1.1.1, p.1.1.2), (P₀ (pathTime w p.1.1) p.1.2.1, p.1.2.2)), p.2)

/-- The graph of an identification of a wall moved along a path. -/
def pathWall (P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ) (w : Fin (l + 1) → ℝ) (x : WallGraph n l) :
    WallGraph n l :=
  (pathSource P P₀ w x.1, (P (pathTime w x.1.1.1) x.2.1, P₀ (pathTime w x.1.1.1) x.2.2))

/-- The graph of a stratum moved along a path. -/
abbrev pathTriple {F B : Type} {E : B → Type} (P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ)
    (w : Fin (l + 1) → ℝ) : GraphInf F E n l → GraphInf F E n l :=
  moveTriple (fun s => P (ExtSimplex.stepTime w s)) fun s => P₀ (ExtSimplex.stepTime w s)

/-- In length `k` to `k'` a path matches the coordinates of the stratum and the radial coordinate
of the wall of codimension `i + 1`. -/
structure IsWallPath (k k' i : ℕ) (P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ) : Prop where
  coord : ∀ t v, (stratumCoords k' (i + 1)).indicator (P t v) =
    P t ((stratumCoords k (i + 1)).indicator v)
  coord_linear : ∀ t v, (stratumCoords k' (i + 1)).indicator (P₀ t v) =
    P₀ t ((stratumCoords k (i + 1)).indicator v)
  radial : ∀ t v, P t v (radialCoord k' i) = v (radialCoord k i)
  radial_linear : ∀ t v, P₀ t v (radialCoord k' i) = v (radialCoord k i)

variable {P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ}

/-- The moved sources are distinct. -/
theorem pathSource_injective (hP : IsCoordPath P P₀) (w : Fin (l + 1) → ℝ) :
    Function.Injective (pathSource (n := n) P P₀ w) := by
  intro p q h
  have ht : p.1.1.2 = q.1.1.2 := (congrArg (fun x => x.1.1.2) h :)
  have he : pathTime w q.1.1 = pathTime w p.1.1 := by simp only [pathTime, ht]
  have h1 : P (pathTime w p.1.1) p.1.1.1 = P (pathTime w q.1.1) q.1.1.1 :=
    (congrArg (fun x => x.1.1.1) h :)
  have h2 : P₀ (pathTime w p.1.1) p.1.2.1 = P₀ (pathTime w q.1.1) q.1.2.1 :=
    (congrArg (fun x => x.1.2.1) h :)
  rw [he] at h1 h2
  exact Prod.ext (Prod.ext (Prod.ext (hP.injective _ h1) ht)
    (Prod.ext (hP.injective_linear _ h2) (congrArg (fun x => x.1.2.2) h :)))
    (congrArg Prod.snd h :)

/-- **An identification of a wall moved along a path is one.** -/
theorem isWallMap_path (hP : IsCoordPath P P₀) {i : ℕ} (hi : IsWallPath k k' i P P₀)
    {D : Set (FamilyVector n l × PointVector)} {W : Set (WallGraph n l)}
    (h : IsWallMap k i D W)
    (hD : ∃ r, ∀ p ∈ D, ∃ a u : Fin r → ℝ, p.1.1.1 = extendZero r a ∧ p.1.2.1 = extendZero r u)
    (w : Fin (l + 1) → ℝ) :
    IsWallMap k' i (pathSource P P₀ w '' D) (pathWall P P₀ w '' W) := by
  obtain ⟨ι, hW, hc, hinj, hproj, hpt, hlin, hsm⟩ := h
  obtain ⟨r, hr⟩ := hD
  obtain ⟨g, g₀, hgc, hgc₀, hg, hg₀⟩ := hP.exists_leftInverse r
  let back : TotalInf n l → TotalInf n l := fun x => (g (pathTime w x) x.1, x.2)
  let inv : FamilyVector n l × PointVector → FamilyVector n l × PointVector := fun p =>
    ((back p.1.1, (g₀ (pathTime w p.1.1) p.1.2.1, p.1.2.2)), p.2)
  have hinvp : ∀ p ∈ D, inv (pathSource P P₀ w p) = p := fun p hp => by
    obtain ⟨a, u, ha, hu⟩ := hr p hp
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · show g (pathTime w p.1.1) (P (pathTime w p.1.1) p.1.1.1) = p.1.1.1
      rw [ha, hg]
    · show g₀ (pathTime w p.1.1) (P₀ (pathTime w p.1.1) p.1.2.1) = p.1.2.1
      rw [hu, hg₀]
  have htime : Continuous (pathTime (n := n) w) :=
    ((CobordismProgram.Retract.contDiff_weightTime w).continuous.comp continuous_subtype_val).comp
      (continuous_snd.comp continuous_snd)
  have hback : Continuous back :=
    (hgc.comp (htime.prodMk continuous_fst)).prodMk continuous_snd
  have hinvc : Continuous inv := by
    refine Continuous.prodMk (Continuous.prodMk (hback.comp (continuous_fst.comp continuous_fst))
      (Continuous.prodMk (hgc₀.comp (f := fun p : FamilyVector n l × PointVector =>
        (pathTime w p.1.1, p.1.2.1)) ?_) ?_)) continuous_snd
    · exact (htime.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
  let ι' : FamilyVector n l × PointVector → PointVector := fun p =>
    (P (pathTime w p.1.1) (ι (inv p)).1, P₀ (pathTime w p.1.1) (ι (inv p)).2)
  have hι : ∀ p ∈ D, ι' (pathSource P P₀ w p) =
      (P (pathTime w p.1.1) (ι p).1, P₀ (pathTime w p.1.1) (ι p).2) := fun p hp => by
    simp only [ι', hinvp p hp]
    rfl
  refine ⟨ι', ?_, ?_, ?_, ?_, ?_, fun s e => ?_, ?_⟩
  · subst hW
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun p hp => Prod.ext rfl (hι p hp).symm
  · have hcι : ContinuousOn (fun p => ι (inv p)) (pathSource P P₀ w '' D) :=
      hc.comp hinvc.continuousOn fun _ ⟨q, hq, e⟩ => e ▸ (hinvp q hq).symm ▸ hq
    have ht' : ContinuousOn (fun p : FamilyVector n l × PointVector => pathTime w p.1.1)
        (pathSource P P₀ w '' D) :=
      (htime.comp (continuous_fst.comp continuous_fst)).continuousOn
    exact (hP.continuous.comp_continuousOn (ht'.prodMk (continuous_fst.comp_continuousOn
      hcι))).prodMk
      (hP.continuous_linear.comp_continuousOn (ht'.prodMk (continuous_snd.comp_continuousOn hcι)))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    simp only [hι p hp, hι q hq] at he
    have ht : p.1.1.2 = q.1.1.2 := (congrArg (fun x => x.2.1) he :)
    have he' : pathTime w q.1.1 = pathTime w p.1.1 := by simp only [pathTime, ht]
    have h1 : P (pathTime w p.1.1) (ι p).1 = P (pathTime w q.1.1) (ι q).1 :=
      (congrArg (fun x => x.1.1) he :)
    have h2 : P₀ (pathTime w p.1.1) (ι p).2 = P₀ (pathTime w q.1.1) (ι q).2 :=
      (congrArg (fun x => x.1.2) he :)
    rw [he'] at h1 h2
    rw [hinj hp hq (Prod.ext (Prod.ext (hP.injective _ h1) (hP.injective_linear _ h2))
      (congrArg Prod.snd he :))]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hproj p hp
    rw [hι p hp]
    exact ⟨(hi.coord _ _).trans (congrArg (P _) h1), (hi.coord_linear _ _).trans
        (congrArg (P₀ _) h2),
      (hi.radial _ _).trans h3, (hi.radial_linear _ _).trans h4⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e1 e2
    have h := congrArg back e1
    change back (pathSource P P₀ w p).1.1 = back (pathSource P P₀ w q).1.1 at h
    have hp' : back (pathSource P P₀ w p).1.1 = p.1.1 := congrArg (fun x => x.1.1) (hinvp p hp)
    have hq' : back (pathSource P P₀ w q).1.1 = q.1.1 := congrArg (fun x => x.1.1) (hinvp q hq)
    rw [hp', hq'] at h
    rw [hι p hp, hι q hq]
    show P (pathTime w p.1.1) (ι p).1 = P (pathTime w q.1.1) (ι q).1
    rw [hpt p hp q hq h e2, h]
  · obtain ⟨L₀, hL₀⟩ := hP.linear (pathTime w s)
    obtain ⟨L, hL⟩ := hlin (back s) e
    obtain ⟨G, hG⟩ := L₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun v v' hv =>
      hP.injective_linear (pathTime w s) (by rw [hL₀, hL₀, hv]))
    refine ⟨L₀ ∘ₗ L ∘ₗ (G.prodMap LinearMap.id).prodMap LinearMap.id, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ e1 e2
    have ht : pathTime w p.1.1 = pathTime w s := (congrArg (pathTime w) e1 :)
    have hb : p.1.1 = back s :=
      (congrArg (fun x => x.1.1) (hinvp p hp)).symm.trans (congrArg back e1)
    have hGv : G (P₀ (pathTime w p.1.1) p.1.2.1) = p.1.2.1 := by
      rw [ht, hL₀]
      exact LinearMap.congr_fun hG _
    rw [hι p hp]
    show P₀ (pathTime w p.1.1) (ι p).2 =
      L₀ (L ((G (P₀ (pathTime w p.1.1) p.1.2.1), p.1.2.2), p.2.2))
    rw [hGv, ← hL p hp hb e2, ht, hL₀]
  · rintro _ ⟨p₀, hp₀, rfl⟩
    obtain ⟨U, hU, hpU, q, q', Ψ, ⟨hΨ, hΨc⟩, hrep⟩ := hsm p₀ hp₀
    obtain ⟨R, A, b, hA, hb, hAb, hA₀⟩ := hP.finite q'
    refine ⟨back ⁻¹' U, hU.preimage hback, ?_, q, R,
      fun x e => A (pathTime w x) (Ψ (back x) e) + b (pathTime w x),
      ⟨fun x hx => ((A _).contDiff.comp (hΨ _ hx)).add contDiff_const, fun d => ?_⟩, ?_⟩
    · show back (pathSource P P₀ w p₀).1.1 ∈ U
      rw [show back (pathSource P P₀ w p₀).1.1 = p₀.1.1 from
        congrArg (fun x => x.1.1) (hinvp p₀ hp₀)]
      exact hpU
    · have hcd : ∀ x ∈ back ⁻¹' U, ∀ e,
          iteratedFDeriv ℝ d (fun e => A (pathTime w x) (Ψ (back x) e) + b (pathTime w x)) e =
            (A (pathTime w x)).compContinuousMultilinearMap (iteratedFDeriv ℝ d (Ψ (back x)) e) +
              iteratedFDeriv ℝ d (fun _ : Fin q → ℝ => b (pathTime w x)) e := fun x hx e => by
        have h1 : ContDiff ℝ d (Ψ (back x)) := (hΨ _ hx).of_le (WithTop.coe_le_coe.2 le_top)
        rw [← (A (pathTime w x)).iteratedFDeriv_comp_left h1.contDiffAt le_rfl]
        exact iteratedFDeriv_add_apply ((A _).contDiff.comp h1).contDiffAt
          contDiff_const.contDiffAt
      refine ContinuousOn.congr ?_ fun p hp => hcd p.1 hp.1 p.2
      have ht₁ : Continuous fun p : TotalInf n l × (Fin q → ℝ) => pathTime w p.1 :=
        htime.comp continuous_fst
      refine ContinuousOn.add (ContinuousOn.clm_apply
        ((((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => Fin q → ℝ)
          (Fin q' → ℝ) (Fin R → ℝ)).continuous.comp (hA.continuous.comp ht₁))).continuousOn)
        ((hΨc d).comp (f := fun p : TotalInf n l × (Fin q → ℝ) => (back p.1, p.2))
          ((hback.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => hp))
        (Continuous.continuousOn ?_)
      cases d with
      | zero =>
        simp only [iteratedFDeriv_zero_eq_comp]
        exact (continuousMultilinearCurryFin0 ℝ (Fin q → ℝ) (Fin R → ℝ)).symm.continuous.comp
          (hb.comp ht₁)
      | succ d =>
        simp only [iteratedFDeriv_succ_const]
        exact continuous_const
    · rintro _ ⟨p, hp, rfl⟩ hpU' h0
      have hb' : back (pathSource P P₀ w p).1.1 = p.1.1 :=
        congrArg (fun x => x.1.1) (hinvp p hp)
      have hU' : p.1.1 ∈ U := hb' ▸ hpU'
      have hv : p.1.2 = 0 := by
        refine Prod.ext (hP.injective_linear (pathTime w p.1.1) ?_) (congrArg Prod.snd h0 :)
        obtain ⟨L₀, hL₀⟩ := hP.linear (pathTime w p.1.1)
        have h1 : P₀ (pathTime w p.1.1) p.1.2.1 = 0 := congrArg Prod.fst h0
        rw [h1, show (0 : (ℕ → ℝ) × (Fin n → ℝ)).1 = 0 from rfl, hL₀, map_zero]
      obtain ⟨e, u, he, hι'⟩ := hrep p hp hU' hv
      refine ⟨e, u, he, ?_⟩
      rw [hι p hp, hι']
      simp only [hb', show pathTime w (pathSource P P₀ w p).1.1 = pathTime w p.1.1 from rfl]
      rw [← hAb, ← hA₀]
      have hd : fderiv ℝ (fun e => A (pathTime w p.1.1) (Ψ p.1.1 e) + b (pathTime w p.1.1)) e u =
          A (pathTime w p.1.1) (fderiv ℝ (Ψ p.1.1) e u) := by
        have hh := (((A (pathTime w p.1.1)).hasFDerivAt.comp e
          (((hΨ _ hU').differentiable (by simp)) e).hasFDerivAt).add_const
            (b (pathTime w p.1.1))).fderiv
        exact congrArg (fun T : (Fin q → ℝ) →L[ℝ] (Fin R → ℝ) => T u) hh
      exact Prod.ext rfl (congrArg (extendZero R) hd).symm

/-- Paths commute with restriction along maps of extended simplices. -/
theorem preimage_map_pathWall {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ) (W : Set (WallGraph n l)) :
    WallGraph.map f ⁻¹' (pathWall P P₀ w '' W) =
      pathWall P P₀ (w ∘ f) '' (WallGraph.map f ⁻¹' W) := by
  have key : ∀ x : WallGraph n l', WallGraph.map f (pathWall P P₀ (w ∘ f) x) =
      pathWall P P₀ w (WallGraph.map f x) := fun x => by
    simp [pathWall, pathSource, WallGraph.map, mapSource, TotalInf.map, pathTime,
      ExtSimplex.stepTime_map]
  ext z
  constructor
  · rintro ⟨y, hy, hyz⟩
    let y' : WallGraph n l' := ((((y.1.1.1.1, z.1.1.1.2), y.1.1.2), y.1.2), y.2)
    have h2 : y.1.1.1.2 = (z.1.1.1.2.1, ExtSimplex.map f z.1.1.1.2.2) :=
      congrArg (fun q : WallGraph n l => q.1.1.1.2) hyz
    have hy' : WallGraph.map f y' = y :=
      Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl h2.symm) rfl) rfl) rfl
    refine ⟨y', show WallGraph.map f y' ∈ W from hy'.symm ▸ hy, ?_⟩
    have h : WallGraph.map f (pathWall P P₀ (w ∘ f) y') = WallGraph.map f z := by
      rw [key, hy', hyz]
    refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) ?_) ?_
    · exact congrArg (fun q : WallGraph n l => q.1.1.1.1) h
    · exact congrArg (fun q : WallGraph n l => q.1.1.2) h
    · exact congrArg (fun q : WallGraph n l => q.1.2) h
    · exact congrArg (fun q : WallGraph n l => q.2) h
  · rintro ⟨y, hy, rfl⟩
    exact ⟨WallGraph.map f y, hy, (key y).symm⟩

section Shape

variable {X : StructuredShape n k} {hk : k' ≤ k}

/-- The domain of an identification moves with the stratum. -/
theorem wallDomain_path (X : StructuredShape n k) (hk : k' ≤ k) (i : Fin k')
    (j : Fin ((i : ℕ) + 1)) (w : Fin (l + 1) → ℝ) (G : Set (X.Graph (i.castLE hk).succ l)) :
    (X.truncate k' hk).wallDomain i j (pathTriple P P₀ w '' G) =
      pathSource P P₀ w '' X.wallDomain (i.castLE hk) j G := by
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, zE, hE, hx, rfl⟩
    exact ⟨_, ⟨z, hz, zE, hE, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, zE, hE, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, zE, hE, hx, rfl⟩

/-- A unit of a radial coordinate passes, from length `k` to `k'`, through a path. -/
def KeepsSingle (k k' i : ℕ) (P : ℝ → (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ t a v, P t (Pi.single (radialCoord k i) a + v) = Pi.single (radialCoord k' i) a + P t v

/-- **A path commutes with the product with the cones.** -/
theorem coneGraph_path (hP : IsCoordPath P P₀) (i : Fin k') (j : Fin ((i : ℕ) + 1))
    (hs : KeepsSingle k k' i P) (hs₀ : KeepsSingle k k' i P₀) (w : Fin (l + 1) → ℝ)
    (G : Set (X.Graph (i.castLE hk).succ l)) (W : Set (WallGraph n l)) :
    (X.truncate k' hk).coneGraph i j (pathTriple P P₀ w '' G) (pathWall P P₀ w '' W) =
      pathTriple P P₀ w '' X.coneGraph (i.castLE hk) j G W := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, zE, hE, p, ⟨x, hx, he⟩, a, b, ha, hv, h1, h2, h3⟩
    have hx1 : x.1 = (y.1, zE.1.1) := pathSource_injective hP w (congrArg Prod.fst he :)
    obtain ⟨x1, x2⟩ := x
    change x1 = _ at hx1
    subst hx1
    obtain rfl : (P (pathTime w y.1.1) x2.1, P₀ (pathTime w y.1.1) x2.2) = p :=
      (congrArg Prod.snd he :)
    let x' : X.Graph (j.castLE (Nat.succ_le_succ (i.castLE hk).isLt.le)) l :=
      (((Pi.single (radialCoord k i) a + x2.1, y.1.1.2),
        (Pi.single (radialCoord k i) b + x2.2, y.1.2.2)), zE.2)
    refine ⟨x', ⟨y, hy, zE, hE, x2, hx, a, b, ha, hv, rfl, rfl, rfl⟩,
      Prod.ext (Prod.ext ?_ ?_) h3.symm⟩
    · refine Eq.trans ?_ h1.symm
      exact Prod.ext (hs (pathTime w y.1.1) a x2.1) rfl
    · refine Eq.trans ?_ h2.symm
      exact Prod.ext (hs₀ (pathTime w y.1.1) b x2.2) rfl
  · rintro ⟨x, ⟨y, hy, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩, rfl⟩
    refine ⟨_, ⟨y, hy, rfl⟩, zE, hE, _, ⟨_, hp, rfl⟩, a, b, ha, hv,
      Prod.ext ?_ ?_, Prod.ext ?_ ?_, h3⟩
    · show P (ExtSimplex.stepTime w x.1.1.2.2) x.1.1.1 = _
      rw [h1]
      exact hs _ _ _
    · show x.1.1.2 = y.1.1.2
      rw [h1]
    · show P₀ (ExtSimplex.stepTime w x.1.1.2.2) x.1.2.1 = _
      rw [h1, h2]
      exact hs₀ _ _ _
    · show x.1.2.2 = y.1.2.2
      rw [h2]

/-- **A path respects the corners.** -/
theorem IsNested.path (hP : IsCoordPath P P₀) {i : Fin k'} {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    {G : Set (X.Graph (i.castLE hk).succ l)}
    {Wij Wii' Wi'j : Set (WallGraph n l)} (h : X.IsNested (i.castLE hk) i' j ε G Wij Wii' Wi'j)
    (hs : KeepsSingle k k' i P) (hs₀ : KeepsSingle k k' i P₀)
    (hs' : KeepsSingle k k' i' P) (hs₀' : KeepsSingle k k' i' P₀) (w : Fin (l + 1) → ℝ) :
    (X.truncate k' hk).IsNested i i' j ε (pathTriple P P₀ w '' G) (pathWall P P₀ w '' Wij)
      (pathWall P P₀ w '' Wii') (pathWall P P₀ w '' Wi'j) := by
  intro _ ⟨zS, hS, hzS⟩ eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv ⟨y₀, hy₀, hye⟩
    ⟨q₀, hq₀, hqe⟩ hq'
  subst hzS
  let t := pathTime w zS.1.1
  have hy1 : y₀.1 = (zS.1, eS.1.1) := pathSource_injective hP w (congrArg Prod.fst hye :)
  obtain ⟨y1, y2⟩ := y₀
  change y1 = _ at hy1
  subst hy1
  obtain rfl : (P t y2.1, P₀ t y2.2) = y := (congrArg Prod.snd hye :)
  have hq1 : q₀.1 = (((Pi.single (radialCoord k i) a + y2.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + y2.2, zS.1.2.2)), e') := by
    refine pathSource_injective hP w ((congrArg Prod.fst hqe :).trans ?_)
    exact Prod.ext (Prod.ext (Prod.ext (hs _ _ _).symm rfl) (Prod.ext (hs₀ _ _ _).symm rfl)) rfl
  obtain ⟨q1, q2⟩ := q₀
  change q1 = _ at hq1
  subst hq1
  obtain rfl : (P t q2.1, P₀ t q2.2) = q := (congrArg Prod.snd hqe :)
  have key := h zS hS eS heS y2 e' q2 q' a a' b b' ha ha1 ha' ha'1 hv hy₀ hq₀ hq'
  have sub : ∀ {Q : ℝ → (ℕ → ℝ) → ℕ → ℝ}, KeepsSingle k k' i Q → ∀ a v,
      Q t (v - Pi.single (radialCoord k i) a) = Q t v - Pi.single (radialCoord k' i) a :=
    fun hQ a v => by
      have h := hQ t a (v - Pi.single (radialCoord k i) a)
      rw [add_sub_cancel] at h
      rw [h, add_sub_cancel_left]
  refine ⟨_, key, Prod.ext rfl (Prod.ext ?_ ?_)⟩
  · show P t (Pi.single (radialCoord k i') a' + q2.1 - Pi.single (radialCoord k i) a) =
      Pi.single (radialCoord k' i') a' + P t q2.1 - Pi.single (radialCoord k' i) a
    rw [sub hs, hs']
  · show P₀ t (Pi.single (radialCoord k i') b' + q2.2 - Pi.single (radialCoord k i) b) =
      Pi.single (radialCoord k' i') b' + P₀ t q2.2 - Pi.single (radialCoord k' i) b
    rw [sub hs₀, hs₀']

end Shape

end CobordismSingularities.Structured.Excision
