/-
The relations among the twists along a plumbing of six bands on a surface of genus two.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Bridge.Proofs.Surface.GenusTwo.OrbifoldModel
import Canon.Bridge.Proofs.Surface.GenusTwo.PointFixed
import Canon.Lemmas.Braid.SixPointKernel

/-!
# The relations among six plumbed twists

A word in the twists along six plumbed bands on a closed surface of genus two acts on the group of
the surface, seen inside the orbifold group of the sphere with six cone points, as the word in the
half twists.  A word of trivial mapping class therefore acts there as a conjugation; if it acts
trivially and avoids the last twist, it acts on the surface without the centre as a conjugation,
the surface having the centre and a path to it fixed.  So the twists satisfy only the relations of
six points, and the first of them is carried to the last by the product of the other five.

## Main results

* `Surface.GenusTwo.IsPlumbed.lift_eq_one`: the kernel.
* `Surface.GenusTwo.IsPlumbed.twistClass_zero_mul`: the first twist.
-/

open scoped Manifold ContDiff unitInterval
open Set Function
open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup (fromPath)
open Canon (SimpleClosedCurve IsTransverseChain markedDiffeomorphismGroup)
open Canon.Band (twistClass twistDiffeo)
open SphereOrbifold (halfTwist wordTwist fourTwist)

noncomputable section

namespace Surface.GenusTwo

variable {T : Canon.ClosedOrientedManifold 2}

/-- A diffeomorphism that induces a conjugation at one point has trivial mapping class. -/
theorem mk_eq_one_of_conj {g : ℕ} (hg : 1 ≤ g) (hT : Canon.IsSurfaceOfType g 0 T.carrier)
    (φ : markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier)) {x : T.carrier}
    (hx : (φ : T.carrier ≃ₜ T.carrier) x = x) (u : FundamentalGroup T.carrier x)
    (h : ∀ a, FundamentalGroup.mapOfEq (Canon.MappingClassGroup.toMap φ)
      hx a = u * a * u⁻¹) :
    Canon.MappingClassGroup.mk T.orientation ∅ φ = 1 := by
  have := hT.connectedSpace
  obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (u⁻¹ : FundamentalGroup T.carrier x))
  refine Canon.MappingClassGroup.mk_eq_one_of_inner (S := T) (g := g) hg hT φ x
    (r.cast hx rfl) fun a => ?_
  have ha := h a
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  have key : ∀ (z : T.carrier) (e : z = x) (γ : Path z z),
      (pathClass (r.cast e rfl).symm).trans ((pathClass γ).trans (pathClass (r.cast e rfl))) =
        (pathClass r).symm.trans (((pathClass γ).cast e.symm e.symm).trans (pathClass r)) := by
    rintro _ rfl γ
    simp
  rw [show FundamentalGroup.map (Canon.MappingClassGroup.toMap φ) x (pathClass γ) =
      fromPath (pathClass (γ.map (φ : T.carrier ≃ₜ T.carrier).continuous)) from rfl,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_mk]
  simp only [Path.Homotopic.Quotient.mk_trans]
  refine (key _ hx _).trans ?_
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map] at ha
  erw [ha]
  calc fromPath (pathClass r) * (u * fromPath (pathClass γ) * u⁻¹) * (fromPath (pathClass r))⁻¹
      = fromPath (pathClass γ) := by
        rw [show fromPath (pathClass r) = u⁻¹ from hr]
        group

namespace IsPlumbed

variable {b : ℕ → ℝ × ℝ → T.carrier} {t : ℕ → ℝ} {ε : ℝ} (H : IsPlumbed b t ε 5)

/-- A twist of an index up to five. -/
theorem twistFix_eq {j : ℕ} (hj : j ≤ 5) : H.twistFix j = H.twistHomeo hj := by
  refine Homeomorph.ext fun y => ?_
  change Canon.Band.twist (H.squeezed (min j 5)) 1 y = _
  rw [min_eq_left hj]
  rfl

/-- Words in the six twists as diffeomorphisms. -/
def twistWord : FreeGroup (Fin 6) →* markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier) :=
  FreeGroup.lift fun k => twistDiffeo T.orientation (H.isAnnularBand k.is_le) 1

/-- A letter is its twist. -/
theorem coe_twistWord_of (k : Fin 6) :
    (H.twistWord (FreeGroup.of k) : T.carrier ≃ₜ T.carrier) = H.twistFix k := by
  rw [H.twistFix_eq k.is_le, twistWord, FreeGroup.lift_apply_of]
  rfl

/-- Words fix what all six twists fix. -/
theorem twistWord_apply_eq_self {y : T.carrier} (hy : ∀ j : Fin 6, H.twistFix j y = y)
    (w : FreeGroup (Fin 6)) : (H.twistWord w : T.carrier ≃ₜ T.carrier) y = y := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; rfl
  | of k => rw [H.coe_twistWord_of]; exact hy k
  | inv_of k ih =>
    rw [map_inv]
    exact (Homeomorph.symm_apply_eq _).2 (by rw [H.coe_twistWord_of]; exact (hy k).symm)
  | mul v v' hv hv' =>
    rw [map_mul]
    exact (congrArg _ hv').trans hv

/-- Words fix the base point. -/
theorem twistWord_base (w : FreeGroup (Fin 6)) :
    (H.twistWord w : T.carrier ≃ₜ T.carrier) H.base = H.base :=
  H.twistWord_apply_eq_self (fun j => H.twistFix_base j) w

/-- Words fix the centre. -/
theorem twistWord_centre (w : FreeGroup (Fin 6)) :
    (H.twistWord w : T.carrier ≃ₜ T.carrier) H.centre = H.centre :=
  H.twistWord_apply_eq_self (fun j => H.twist_centre (by norm_num) (min_le_right j.val 5)) w

/-- The action of a word on the group of the surface. -/
def wordAct (w : FreeGroup (Fin 6)) : FundamentalGroup T.carrier (H.base : T.carrier) →*
    FundamentalGroup T.carrier (H.base : T.carrier) :=
  FundamentalGroup.mapOfEq ((H.twistWord w : T.carrier ≃ₜ T.carrier) : C(T.carrier, T.carrier))
    (H.twistWord_base w)

/-- Words in the six half twists. -/
def halfTwistWord : FreeGroup (Fin 6) →* MulAut (SphereOrbifold 5) :=
  FreeGroup.lift fun k => halfTwist k

/-- Words without the first letter. -/
theorem halfTwistWord_map_succ (w : FreeGroup (Fin 5)) :
    halfTwistWord (FreeGroup.map Fin.succ w) = wordTwist w :=
  DFunLike.congr_fun (FreeGroup.ext_hom (halfTwistWord.comp (FreeGroup.map Fin.succ)) wordTwist
    fun k => by simp [halfTwistWord]) w

variable {ι : FundamentalGroup T.carrier (H.base : T.carrier) →* SphereOrbifold 5}
  (hι : ∀ j ≤ 5, ∀ a, ι (H.surfaceTwist j a) = halfTwist j (ι a))

include hι in
/-- Words act as words in the half twists. -/
theorem map_wordAct (w : FreeGroup (Fin 6)) :
    ∀ a, ι (H.wordAct w a) = halfTwistWord w (ι a) := by
  have hid : ∀ (f : C(T.carrier, T.carrier)) (hf : f H.base = H.base),
      f = ContinuousMap.id _ → ∀ a, FundamentalGroup.mapOfEq f hf a = a := by
    rintro _ _ rfl a
    exact MapOfEq.mapOfEq_id a
  have hmul : ∀ v v' a, H.wordAct (v * v') a = H.wordAct v (H.wordAct v' a) := fun v v' a => by
    rw [wordAct, wordAct, wordAct, ← MapOfEq.mapOfEq_comp_self]
    congr! 2
    rw [map_mul]
    rfl
  have hone : ∀ a, H.wordAct 1 a = a := fun a => hid _ _ (by rw [map_one]; rfl) a
  have hof : ∀ (k : Fin 6) a, ι (H.wordAct (FreeGroup.of k) a) = halfTwist k (ι a) := fun k a => by
    rw [← hι k k.is_le a]
    congr 2
    rw [wordAct, surfaceTwist]
    congr! 2
    exact H.coe_twistWord_of k
  induction w using FreeGroup.induction_on with
  | C1 => simp [hone]
  | of k => intro a; simp [hof, halfTwistWord]
  | inv_of k ih =>
    intro a
    have h := hof k (H.wordAct (FreeGroup.of k)⁻¹ a)
    rw [← hmul, mul_inv_cancel, hone] at h
    rw [h, map_inv, halfTwistWord, FreeGroup.lift_apply_of, MulAut.inv_apply_self]
  | mul v v' hv hv' => intro a; rw [hmul, hv, hv', map_mul, MulAut.mul_apply]

/-- A path to the centre, fixed by all words. -/
theorem exists_path_centre : ∃ w : Path (H.base : T.carrier) H.centre,
    ∀ (v : FreeGroup (Fin 6)) τ, (H.twistWord v : T.carrier ≃ₜ T.carrier) (w τ) = w τ := by
  let r : Path (H.rim (show 3 ≤ 5 by norm_num) : T.carrier) H.centre :=
    { toFun := fun τ => H.disc ((1 - (τ : ℝ) : ℝ) : ℂ)
      continuous_toFun := (H.isOpenEmbedding_disc (by norm_num)).continuous.comp (by fun_prop)
      source' := by simp [H.coe_rim]
      target' := by simp [H.disc_zero] }
  let w : Path ((H.plumbing (show 3 ≤ 5 by norm_num)).corner 0 : T.carrier) H.centre :=
    ((H.lead (show 3 ≤ 5 by norm_num)).map continuous_subtype_val).trans r
  refine ⟨w, fun v τ => H.twistWord_apply_eq_self (fun j => ?_) v⟩
  change H.twistFix j (w τ) = w τ
  simp only [w, Path.trans_apply]
  split_ifs
  · exact congrArg Subtype.val ((Subtype.ext (by
        rw [H.coe_twistY _ (min_le_right j.val 5)]; rfl) :
        H.twistY (show 3 ≤ 5 by norm_num) j (H.lead (by norm_num) _) =
          H.twistY (show 3 ≤ 5 by norm_num) (min j.val 5) (H.lead (by norm_num) _)).trans
        (H.twist_lead _ (min_le_right j.val 5) _))
  · exact H.twist_disc (by norm_num) (min_le_right j.val 5) _

/-- The class of a letter is its twist class. -/
theorem mk_twistWord_of (k : Fin 6) :
    Canon.MappingClassGroup.mk T.orientation ∅ (H.twistWord (FreeGroup.of k)) =
      twistClass T.orientation (H.isAnnularBand k.is_le) 1 := by
  rw [twistWord, FreeGroup.lift_apply_of]
  rfl

variable {c : ℕ → SimpleClosedCurve (𝓡 2) T.carrier}
  (hc : IsTransverseChain c 4) (hb : ∀ i ≤ 5, range (fun x => b i (x, 0)) = (c i).range)

include hc hb

/-- **The first twist is carried to the last.** -/
theorem twistClass_zero_mul (hS : Canon.IsSurfaceOfType 2 0 T.carrier) :
    Canon.MappingClassGroup.mk T.orientation ∅ (H.twistWord (FreeGroup.of 0 *
        (FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3 * FreeGroup.of 4 * FreeGroup.of 5))) =
      Canon.MappingClassGroup.mk T.orientation ∅ (H.twistWord
        (FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3 * FreeGroup.of 4 * FreeGroup.of 5 *
          FreeGroup.of 5)) := by
  obtain ⟨ι, hinj, hran, hι⟩ := H.exists_hom_orbifold hS hc hb
  rw [← mul_inv_eq_one, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
  obtain ⟨u, hu⟩ := hran.ge (show SphereOrbifold.point 5 * SphereOrbifold.point 0 ∈
    (SphereOrbifold.parity (n := 5)).ker by simp [← ofAdd_add, CharTwo.add_self_eq_zero])
  refine mk_eq_one_of_conj (by norm_num) hS _ (H.twistWord_base _) u fun a => hinj ?_
  refine (H.map_wordAct hι _ a).trans ?_
  rw [map_mul ι, map_mul ι, map_inv ι, hu, ← MulAut.conj_apply]
  refine DFunLike.congr_fun ?_ (ι a)
  rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul]
  rw [halfTwistWord]
  simp only [map_mul, FreeGroup.lift_apply_of, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  rw [SphereOrbifold.halfTwist_zero_mul_ascending, map_mul]

/-- **Only the relations of six points.**  A word in the last five twists of trivial class is
trivial for six points. -/
theorem lift_eq_one (hT : Surface.IsOfType T.carrier 2 0 0) {G : Type*} [Group G] {s : ℕ → G}
    (hs : SphereBraid.IsSixPoint s) {w : FreeGroup (Fin 5)}
    (hw : Canon.MappingClassGroup.mk T.orientation ∅ (H.twistWord (FreeGroup.map Fin.succ w)) =
      1) :
    FreeGroup.lift (fun k : Fin 5 => s (k.val + 1)) w = 1 := by
  have hS := hT.isSurfaceOfType_other
  obtain ⟨ι, hinj, hran, hι⟩ := H.exists_hom_orbifold hS hc hb
  have hpar : ∀ g, SphereOrbifold.parity g = 1 → ∃ a, ι a = g := fun g hg => hran.ge hg
  -- a word of trivial class acts by a conjugation
  have hhom := Canon.MappingClassGroup.homotopic_of_mk_eq_mk (hw.trans (map_one _).symm)
  obtain ⟨F⟩ := hhom
  obtain ⟨δ, hδ⟩ := MapOfEq.exists_mapOfEq_eq_conj F
    (H.twistWord_base (FreeGroup.map Fin.succ w)) rfl
  refine SphereOrbifold.lift_eq_one_of_wordTwist hs ⟨ι δ, MulEquiv.ext fun y => ?_⟩ fun v hv => ?_
  · refine (SphereOrbifold.eq_conj_of_eqOn_even (f := (wordTwist w).toMonoidHom) (fun g hg => ?_)
      y).symm
    obtain ⟨a, rfl⟩ := hpar g hg
    rw [MulEquiv.coe_toMonoidHom, ← halfTwistWord_map_succ, ← H.map_wordAct hι, ← map_inv,
      ← map_mul, ← map_mul]
    exact congrArg ι ((hδ a).trans (congrArg (fun e => δ * e * δ⁻¹) (MapOfEq.mapOfEq_id a)))
  -- on the surface without the centre
  set v' := FreeGroup.map Fin.succ (FreeGroup.map Fin.castSucc v)
  have htriv : ∀ a, H.wordAct v' a = a := fun a => hinj (by
    rw [H.map_wordAct hι, halfTwistWord_map_succ, hv, MulAut.one_apply])
  obtain ⟨p, hp⟩ := H.exists_path_centre
  let rest : FreeGroup (Fin 6) → C(({H.centre}ᶜ : Set T.carrier), ({H.centre}ᶜ : Set T.carrier)) :=
    fun z => ⟨fun y => ⟨(H.twistWord z : T.carrier ≃ₜ T.carrier) y, fun h => y.2
      ((H.twistWord z : T.carrier ≃ₜ T.carrier).injective (h.trans (H.twistWord_centre z).symm))⟩,
      ((H.twistWord z : T.carrier ≃ₜ T.carrier).continuous.comp continuous_subtype_val).subtype_mk
        _⟩
  have hrest : ∀ z, rest z H.base = H.base := fun z => Subtype.ext (H.twistWord_base z)
  obtain ⟨d, hd⟩ := exists_conj_of_mapOfEq_eq
    (S := T.carrier) ⟨Manifold.Orientation.ofOther T.orientation, hT⟩ (le_refl 2) _
    (H.twistWord_centre v') (H.twistWord_base v') p (hp v') htriv (rest v') (fun _ => rfl) (hrest v')
  obtain ⟨Λ, -, hΛr, -, hΛe⟩ := H.exists_hom_involutions hS hc hb
  let act : FreeGroup (Fin 4) → FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base →*
      FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base := fun v =>
    FundamentalGroup.mapOfEq (rest (FreeGroup.map Fin.succ (FreeGroup.map Fin.castSucc v)))
      (hrest _)
  have hmul : ∀ u u' c, act (u * u') c = act u (act u' c) := fun u u' c => by
    rw [← MapOfEq.mapOfEq_comp_self]
    congr! 2
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    simp only [rest, map_mul]
    rfl
  have hone : ∀ c, act 1 c = c := fun c => by
    refine Eq.trans ?_ (MapOfEq.mapOfEq_id c)
    congr! 2
  have hact : ∀ u c, Λ (act u c) = fourTwist u (Λ c) := by
    have hof : ∀ k c, Λ (act (FreeGroup.of k) c) = fourTwist (FreeGroup.of k) (Λ c) := fun k c => by
      rw [SphereOrbifold.fourTwist_of, ← hΛe]
      congr 1
      simp only [act, punctureTwist]
      congr! 2
      refine ContinuousMap.ext fun y => Subtype.ext ?_
      simp only [rest, FreeGroup.map.of, ContinuousMap.coe_mk]
      rw [H.coe_twistWord_of]
      rfl
    intro u
    induction u using FreeGroup.induction_on with
    | C1 => simp [hone]
    | of k => exact hof k
    | inv_of k ih =>
      intro c
      have h := hof k (act (FreeGroup.of k)⁻¹ c)
      rw [← hmul, mul_inv_cancel, hone] at h
      rw [h, map_inv, MulAut.inv_apply_self]
    | mul u u' hu hu' => intro c; rw [hmul, hu, hu', map_mul, MulAut.mul_apply]
  refine ⟨Λ d, fun g hg => ?_⟩
  obtain ⟨e, rfl⟩ := hΛr.ge hg
  rw [← hact, show act v e = d * e * d⁻¹ from hd e, map_mul, map_mul, map_inv]

end IsPlumbed

end Surface.GenusTwo
