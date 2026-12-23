/-
Half twists generate the mapping classes of the sphere with marked points.
-/
import Canon.Lemmas.Braid.DiscMotion.Generation
import Canon.Lemmas.Braid.SphereMotion.Follow
import Canon.Lemmas.Braid.StraightenHomeo
import Canon.Lemmas.ConfigurationSpace.Squeeze
import Canon.Lemmas.Topology.SphereFixInfty

/-!
# The mapping classes of the sphere with the marked points `0, …, n - 1` and `∞`

A homeomorphism of the sphere `OnePoint ℂ` that fixes `∞`, maps the points `0, …, n - 1` onto
themselves and is isotopic to the identity is isotopic, through such homeomorphisms, to the map
of a word in the twists of `Canon.Lemmas.Braid.Straighten`: the track of the points along an
isotopy is homotopic to a product of rotation paths, and each rotation path is followed by the
twist of a letter.

## Main definitions

* `Braid.SphereMotion.natPoints n`: the points `0, …, n - 1`.
* `Braid.SphereMotion.wordSphere w`: the map of the word `w` on the sphere.
* `Braid.SphereMotion.markedGroup n`: the homeomorphisms of the sphere that permute the marked
  points `0, …, n - 1, ∞`.

## Main results

* `Braid.SphereMotion.exists_wordSphere_isotopic`: words give all classes fixing `∞`.
-/

open OnePoint Set Filter Topology ConfigurationSpace
open scoped unitInterval

namespace Braid

namespace SphereMotion

variable {n : ℕ}

/-- The points `0, …, n - 1` of the plane. -/
noncomputable def natPoints (n : ℕ) : Set ℂ :=
  range fun k : Fin n => (k.val : ℂ)

/-! ### The twists on the sphere -/

/-- The twist by the angle `φ` about `c` as a homeomorphism of the plane. -/
noncomputable def twistHomeo (c : ℂ) (φ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := Straighten.twist c φ
  invFun := Straighten.twist c (-φ)
  left_inv := Straighten.twist_neg_twist c φ
  right_inv p := by simpa using Straighten.twist_neg_twist c (-φ) p
  continuous_toFun := (Straighten.continuous_twist c).comp (Continuous.prodMk_right φ)
  continuous_invFun := (Straighten.continuous_twist c).comp (Continuous.prodMk_right (-φ))

/-- The twist by the angle `φ` about `c` on the sphere. -/
noncomputable def twistSphere (c : ℂ) (φ : ℝ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (twistHomeo c φ).onePointCongr

/-- The twist by the angle zero is the identity. -/
theorem twistSphere_zero (c : ℂ) : twistSphere c 0 = 1 := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p => exact congrArg _ (Straighten.twist_zero c p)

/-- A twist moves no point further than `2`. -/
theorem norm_twist_sub_le (c : ℂ) (φ : ℝ) (p : ℂ) : ‖Straighten.twist c φ p - p‖ ≤ 2 := by
  rcases le_total (7 / 8) ‖p - c‖ with h | h
  · rw [Straighten.twist_of_le _ h, sub_self, norm_zero]
    norm_num
  · have h1 := norm_sub_le (Straighten.twist c φ p - c) (p - c)
    rw [sub_sub_sub_cancel_right, Straighten.norm_twist_sub] at h1
    linarith

/-- Twists on the sphere depend continuously on the angle and the point. -/
theorem continuous_twistSphere {T : Type*} [TopologicalSpace T] (c : ℂ) {φ : T → ℝ}
    (hφ : Continuous φ) : Continuous fun p : T × OnePoint ℂ => twistSphere c (φ p.1) p.2 := by
  refine continuous_map_of_norm_sub_le (G := fun p : T × ℂ => Straighten.twist c (φ p.1) p.2)
    (C := 2) ((Straighten.continuous_twist c).comp ((hφ.comp continuous_fst).prodMk continuous_snd))
    fun p => norm_twist_sub_le c (φ p.1) p.2

/-- The map of a word as a homeomorphism of the sphere. -/
noncomputable def wordSphere (w : List (Fin (n - 1) × Bool)) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  ({ toFun := Straighten.wordMap w w.length
     invFun := Straighten.wordInv w w.length
     left_inv := Straighten.wordInv_wordMap w _
     right_inv := Straighten.wordMap_wordInv w _
     continuous_toFun := Straighten.continuous_wordMap w _
     continuous_invFun := (Straighten.continuous_wordInv_prod w).comp
       (Continuous.prodMk_right _) } : ℂ ≃ₜ ℂ).onePointCongr

/-- The half twist of a letter on the sphere. -/
noncomputable def letterSphere (a : Fin (n - 1) × Bool) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  twistSphere (Straighten.centre a) (turnAngle a.2 1)

/-- The empty word gives the identity. -/
theorem wordSphere_nil : wordSphere ([] : List (Fin (n - 1) × Bool)) = 1 := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p => exact congrArg ((↑) : ℂ → OnePoint ℂ)
                (Straighten.wordMap_nil (n := n)
                  ((([] : List (Fin (n - 1) × Bool)).length : ℕ) : ℝ) p)

/-- The map of `a :: w` is the map of `w` after the half twist of `a`. -/
theorem wordSphere_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    wordSphere (a :: w) = wordSphere w * letterSphere a := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p => exact congrArg _ (Straighten.wordMap_cons_length a w p)

/-! ### Configurations at the points `0, …, n - 1` -/

/-- The configurations are carried by a homeomorphism of the plane. -/
noncomputable def confMap (e : ℂ ≃ₜ ℂ) : C(Tuples n, Tuples n) :=
  ⟨fun q => ⟨fun k => e (q.1 k), e.injective.comp q.2⟩,
    continuous_induced_rng.2 (continuous_pi fun k =>
      e.continuous.comp ((continuous_apply k).comp continuous_subtype_val))⟩

/-- The affine map that carries the standard punctures to the points `0, …, n - 1`. -/
noncomputable def toNat (n : ℕ) : ℂ ≃ₜ ℂ :=
  MarkedSurface.affineHomeomorph (((n : ℂ) + 1) / 2) (((n : ℂ) - 1) / 2)
    (div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) two_ne_zero)

/-- The affine map on the points of the real axis. -/
theorem toNat_standardCoord (j : ℕ) : toNat n (standardCoord n j : ℂ) = (j : ℂ) := by
  have h : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [toNat, MarkedSurface.affineHomeomorph_apply, standardCoord]
  push_cast
  field_simp
  ring

/-- Motions of the disc as motions of the plane with the points `0, …, n - 1` as standard
configuration. -/
noncomputable def toPlane (n : ℕ) : C(DiscConf n, Tuples n) :=
  (confMap (toNat n)).comp (ofDisc n)

/-- The configuration of the points `0, …, n - 1` with the labels permuted by `α`. -/
noncomputable def natConf (α : Equiv.Perm (Fin n)) : Tuples n :=
  toPlane n (stdConf n α)

/-- The point with the label `k` of a configuration of the points `0, …, n - 1`. -/
theorem natConf_apply (α : Equiv.Perm (Fin n)) (k : Fin n) :
    (natConf α).1 k = ((α k).val : ℂ) :=
  toNat_standardCoord (α k).val

/-- The set of points of a configuration of the points `0, …, n - 1`. -/
theorem range_natConf (α : Equiv.Perm (Fin n)) : range (natConf α).1 = natPoints n := by
  rw [show (natConf α).1 = (fun k : Fin n => (k.val : ℂ)) ∘ α from funext (natConf_apply α),
    α.surjective.range_comp]
  rfl

/-- A path of configurations between labellings of `0, …, n - 1` comes, up to homotopy, from a
path of configurations of the disc. -/
theorem exists_disc_path_homotopic {α β : Equiv.Perm (Fin n)}
    (γ : Path (natConf α) (natConf β)) :
    ∃ γ' : Path (stdConf n α) (stdConf n β), γ.Homotopic (γ'.map (toPlane n).continuous) := by
  have hs : ∀ α : Equiv.Perm (Fin n), ofDisc n (stdConf n α) =
      confMap (toNat n).symm (natConf α) := fun α =>
    Subtype.ext (funext fun k => ((toNat n).symm_apply_apply _).symm)
  have ht : ∀ α : Equiv.Perm (Fin n), stdConf n α = toDisc n (ofDisc n (stdConf n α)) := fun α =>
    (toDisc_ofDisc _ (norm_stdConf_le α)).symm
  let δ : Path (ofDisc n (stdConf n α)) (ofDisc n (stdConf n β)) :=
    (γ.map (confMap (toNat n).symm).continuous).cast (hs α) (hs β)
  refine ⟨(δ.map (toDisc n).continuous).cast (ht α) (ht β), ?_⟩
  have h : γ = δ.map (confMap (toNat n)).continuous := by
    ext t k
    exact ((toNat n).apply_symm_apply _).symm
  obtain ⟨F⟩ := homotopic_map_toDisc δ (norm_stdConf_le α) (norm_stdConf_le β)
  rw [h]
  have h2 : δ.Homotopic _ := ⟨F⟩
  have h3 := Path.Homotopic.map h2 (confMap (n := n) (toNat n))
  refine h3.trans ?_
  rw [show (((δ.map (toDisc n).continuous).cast (ht α) (ht β)).map (toPlane n).continuous) = _ from
    Path.ext (funext fun t => rfl)]
  exact Path.Homotopic.refl _

/-- The twist of a letter follows a rotation path. -/
theorem follows_rotPath (i : Fin (n - 1)) (b : Bool) (α : Equiv.Perm (Fin n)) :
    Follows (fun t : I => twistSphere (Straighten.centre (i, !b))
      ((bif b then Real.pi else -Real.pi) * (t : ℝ)))
      ((rotPath n i b α).map (toPlane n).continuous) := by
  refine ⟨continuous_twistSphere _ (φ := fun t : I => (bif b then Real.pi else -Real.pi) * (t : ℝ))
      (by fun_prop), ?_, fun t => rfl, fun t k => ?_⟩
  · rw [Set.Icc.coe_zero, mul_zero, twistSphere_zero]
  · refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    show Straighten.twist _ _ ((natConf α).1 k) = toNat n (rotPoint n i b (α k) t)
    rw [natConf_apply]
    generalize α k = j
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hc : Straighten.centre (i, !b) = (i.val : ℂ) + 1 / 2 := rfl
    by_cases h1 : (j : ℕ) = i
    · rw [rotPoint_of_near (standardCoord_sub_standardMid_left h1) (by norm_num), toNat,
        MarkedSurface.affineHomeomorph_apply, Straighten.twist_of_ge _ (by
          rw [hc, h1]; norm_num), hc, h1, standardMid]
      push_cast
      field_simp
      ring
    by_cases h2 : (j : ℕ) = i + 1
    · rw [rotPoint_of_near (standardCoord_sub_standardMid_right h2) (by norm_num), toNat,
        MarkedSurface.affineHomeomorph_apply, Straighten.twist_of_ge _ (by
          rw [hc, h2]; push_cast; norm_num [add_sub_add_left_eq_sub]), hc, h2, standardMid]
      push_cast
      field_simp
      ring
    rw [rotPoint_of_far h1 h2, toNat_standardCoord, Straighten.twist_of_le]
    have he : (j.val : ℂ) - Straighten.centre (i, !b) =
        (((j.val : ℝ) - i.val - 1 / 2 : ℝ) : ℂ) := by
      rw [hc]
      push_cast
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, le_abs]
    rcases Nat.lt_or_ge j.val i.val with h | h
    · have h3 : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      right
      linarith
    · have h3 : (i.val : ℝ) + 2 ≤ j.val := by
        have : i.val + 2 ≤ j.val := by omega
        exact_mod_cast this
      left
      linarith

/-- The end of the twist that follows a rotation path is the half twist of a letter. -/
theorem twistSphere_one (i : Fin (n - 1)) (b : Bool) :
    twistSphere (Straighten.centre (i, !b)) ((bif b then Real.pi else -Real.pi) * ((1 : I) : ℝ)) =
      letterSphere (i, !b) := by
  rw [letterSphere, Set.Icc.coe_one, mul_one]
  cases b <;> simp [turnAngle_false_of_one_le le_rfl, turnAngle_true_of_one_le le_rfl]

/-- A rotation word is followed by the map of a word of letters. -/
theorem exists_wordSphere_of_isRotWord {α β : Equiv.Perm (Fin n)}
    {q : Path.Homotopic.Quotient (stdConf n α) (stdConf n β)} (hq : IsRotWord n α β q) :
    ∀ γ : Path (stdConf n α) (stdConf n β), Path.Homotopic.Quotient.mk γ = q →
      ∀ A, Follows A (γ.map (toPlane n).continuous) →
        ∃ w : List (Fin (n - 1) × Bool),
          Homeomorph.IsotopicThrough (planeGroup (natPoints n)) (A 1) (wordSphere w) := by
  induction hq with
  | refl α =>
    intro γ hγ A hA
    refine ⟨[], ?_⟩
    have h1 : γ.Homotopic (Path.refl _) := Path.Homotopic.Quotient.exact hγ
    have hB : Follows (fun _ => (1 : OnePoint ℂ ≃ₜ OnePoint ℂ))
        ((Path.refl (stdConf n α)).map (toPlane n).continuous) :=
      ⟨continuous_snd, rfl, fun _ => rfl, fun t k => rfl⟩
    rw [wordSphere_nil]
    exact hA.isotopicThrough_of_homotopic hB (h1.map (toPlane n))
      (range_natConf α) (range_natConf α)
  | cons α β i b q _ ih =>
    intro γ hγ A hA
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨B, hB⟩ := exists_follows (δ.map (toPlane n).continuous)
    obtain ⟨w, hw⟩ := ih δ rfl B hB
    refine ⟨(i, !b) :: w, ?_⟩
    have h1 : γ.Homotopic ((rotPath n i b α).trans δ) := by
      refine Path.Homotopic.Quotient.exact (hγ.trans ?_)
      rfl
    have h2 := hA.isotopicThrough_of_homotopic ((follows_rotPath i b α).trans hB)
      (by rw [← Path.map_trans]; exact h1.map (toPlane n))
      (range_natConf α) (range_natConf β)
    rw [wordSphere_cons]
    refine h2.trans ?_
    have hL : letterSphere (i, !b) ∈ planeGroup (natPoints n) := by
      have h3 := (follows_rotPath i b α).mem_planeGroup (range_natConf α)
        (range_natConf (BraidGroup.adjSwap n i * α))
      rwa [twistSphere_one] at h3
    have e1 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 := by
      rw [Set.Icc.coe_one, projIcc_of_right_le _ (by norm_num)]
      rfl
    have e2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ)) = 1 := by
      rw [Set.Icc.coe_one, projIcc_of_right_le _ (by norm_num)]
      rfl
    simp only [e1, e2, twistSphere_one]
    exact hw.mul (Homeomorph.IsotopicThrough.refl hL)

/-! ### The classes that fix `∞` -/

/-- **Words give all classes fixing `∞`.**  A homeomorphism of the sphere that is isotopic to the
identity, fixes `∞` and maps `0, …, n - 1` onto themselves is isotopic through such homeomorphisms
to the map of a word. -/
theorem exists_wordSphere_isotopic {g : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hg : g.IsotopicB (Homeomorph.refl _)) (hgP : g ∈ planeGroup (natPoints n)) :
    ∃ w : List (Fin (n - 1) × Bool),
      Homeomorph.IsotopicThrough (planeGroup (natPoints n)) g (wordSphere w) := by
  obtain ⟨hinf, himg⟩ := mem_planeGroup.1 hgP
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    (Homeomorph.isotopicThrough_fixing_infty hg hinf)
  choose h hh hhF using hF
  have hne : ∀ t k, F (t, ((natConf (n := n) 1).1 k : OnePoint ℂ)) ≠ ∞ := fun t k he =>
    coe_ne_infty _ ((h t).injective (((hhF t _).trans he).trans (hh t ∞ rfl).symm))
  choose e he using fun t k => ne_infty_iff_exists.1 (hne t k)
  have hperm : ∀ k : Fin n, ∃ j : Fin n,
      g ((k.val : ℂ) : OnePoint ℂ) = ((j.val : ℂ) : OnePoint ℂ) := by
    intro k
    have h1 : g ((k.val : ℂ) : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' natPoints n :=
      himg ▸ mem_image_of_mem g (mem_image_of_mem _ (mem_range_self k))
    obtain ⟨-, ⟨j, rfl⟩, hj⟩ := h1
    exact ⟨j, hj.symm⟩
  choose perm hperm using hperm
  have hperm_inj : Function.Injective perm := fun k l hkl => Fin.val_injective <| by
    have h1 : g ((k.val : ℂ) : OnePoint ℂ) = g ((l.val : ℂ) : OnePoint ℂ) := by
      rw [hperm, hperm, hkl]
    exact_mod_cast coe_injective (g.injective h1)
  let β : Equiv.Perm (Fin n) :=
    Equiv.ofBijective perm ⟨hperm_inj, Finite.injective_iff_surjective.1 hperm_inj⟩
  let γ : Path (natConf 1) (natConf β) :=
    { toFun := fun t => ⟨e t, fun k l hkl => (natConf 1).2 <| coe_injective <|
        (h t).injective <| by rw [hhF, hhF, ← he, ← he, hkl]⟩
      continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k =>
        isOpenEmbedding_coe.isInducing.continuous_iff.2
          ((F.continuous.comp (Continuous.prodMk_left _)).congr fun t => (he t k).symm))
      source' := Subtype.ext (funext fun k => coe_injective ((he 0 k).trans (hF0 _)))
      target' := Subtype.ext (funext fun k => coe_injective <| (he 1 k).trans <| by
        rw [hF1, natConf_apply, natConf_apply, Equiv.Perm.one_apply]
        exact hperm k) }
  have hA : Follows h γ := by
    refine ⟨F.continuous.congr fun p => (hhF p.1 p.2).symm, ?_, fun t => hh t ∞ rfl,
      fun t k => (hhF t _).trans (he t k).symm⟩
    ext x
    rw [hhF, hF0]
  obtain ⟨γ', hγ'⟩ := exists_disc_path_homotopic γ
  obtain ⟨B, hB⟩ := exists_follows (γ'.map (toPlane n).continuous)
  obtain ⟨w, hw⟩ := exists_wordSphere_of_isRotWord (isRotWord_of_path n 1 β γ') γ' rfl B hB
  refine ⟨w, ?_⟩
  have h1 := (hA.isotopicThrough_of_homotopic hB hγ' (range_natConf 1) (range_natConf β)).trans hw
  rwa [show h 1 = g from Homeomorph.ext fun x => (hhF 1 x).trans (hF1 x)] at h1

/-! ### All classes -/

/-- The homeomorphisms of the sphere that permute the marked points `0, …, n - 1, ∞`. -/
noncomputable def markedGroup (n : ℕ) : Subgroup (OnePoint ℂ ≃ₜ OnePoint ℂ) :=
  Homeomorph.preserving (insert ∞ (((↑) : ℂ → OnePoint ℂ) '' natPoints n))

/-- The marked homeomorphisms that fix `∞` are those of the group of `0, …, n - 1`. -/
theorem mem_planeGroup_iff {g : OnePoint ℂ ≃ₜ OnePoint ℂ} :
    g ∈ planeGroup (natPoints n) ↔ g ∈ markedGroup n ∧ g ∞ = ∞ := by
  have hne : (∞ : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' natPoints n := fun ⟨z, _, hz⟩ =>
    coe_ne_infty z hz
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_planeGroup.1 h
    refine ⟨?_, h1⟩
    show g '' insert ∞ _ = _
    rw [image_insert_eq, h1, h2]
  · rintro ⟨h, h1⟩
    refine mem_planeGroup.2 ⟨h1, ?_⟩
    have h3 : g '' insert ∞ (((↑) : ℂ → OnePoint ℂ) '' natPoints n) =
        insert ∞ (((↑) : ℂ → OnePoint ℂ) '' natPoints n) := h
    have hne' : (∞ : OnePoint ℂ) ∉ g '' (((↑) : ℂ → OnePoint ℂ) '' natPoints n) :=
      fun ⟨y, hy, hy'⟩ => hne (g.injective (hy'.trans h1.symm) ▸ hy)
    rw [image_insert_eq, h1] at h3
    rw [← insert_sdiff_self_of_notMem hne', h3, insert_sdiff_self_of_notMem hne]

/-- The half twist of a letter on the sphere maps the marked points onto themselves. -/
theorem letterSphere_mem_planeGroup (a : Fin (n - 1) × Bool) :
    letterSphere a ∈ planeGroup (natPoints n) := by
  have h := (follows_rotPath a.1 (!a.2) 1).mem_planeGroup (range_natConf 1)
    (range_natConf (BraidGroup.adjSwap n a.1 * 1))
  rwa [twistSphere_one, Bool.not_not] at h

/-- The half twist of a letter is isotopic to the identity on the sphere. -/
theorem isotopicThrough_top_letterSphere (a : Fin (n - 1) × Bool) :
    Homeomorph.IsotopicThrough ⊤ (letterSphere a) 1 := by
  refine (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p : I × OnePoint ℂ => twistSphere
    (Straighten.centre a) ((p.1 : ℝ) * turnAngle a.2 1) p.2,
    continuous_twistSphere (φ := fun t : I => (t : ℝ) * turnAngle a.2 1) _ (by fun_prop)⟩,
    fun x => ?_, fun x => ?_,
    fun t => ⟨twistSphere (Straighten.centre a) ((t : ℝ) * turnAngle a.2 1),
      Subgroup.mem_top _, fun x => rfl⟩⟩).symm
  · simp [twistSphere_zero]
  · simp [letterSphere]

/-- The products of half twists permute the marked points, fix `∞` and are isotopic to the
identity. -/
theorem mem_closure_letterSphere {u : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hu : u ∈ Subgroup.closure (range (letterSphere (n := n)))) :
    u ∈ planeGroup (natPoints n) ∧ Homeomorph.IsotopicThrough ⊤ u 1 := by
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨letterSphere_mem_planeGroup a, isotopicThrough_top_letterSphere a⟩
  | one => exact ⟨one_mem _, Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _)⟩
  | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, hx.2.mul_one hy.2⟩
  | inv x _ hx => exact ⟨inv_mem hx.1, hx.2.inv_one⟩

/-- The map of a word is a product of half twists. -/
theorem wordSphere_mem_closure (w : List (Fin (n - 1) × Bool)) :
    wordSphere w ∈ Subgroup.closure (range (letterSphere (n := n))) := by
  induction w with
  | nil => exact wordSphere_nil (n := n) ▸ one_mem _
  | cons a w ih => exact wordSphere_cons a w ▸ mul_mem ih (Subgroup.subset_closure ⟨a, rfl⟩)

end SphereMotion

end Braid
