import Canon.Braid.Homological.HalfTwist
import Canon.Braid.Homological.Representation
import Canon.Lemmas.Topology.DiscHomogeneous

/-!
# Changing the marked points of the disc

Let `P` and `Q` be two finite sets of marked interior points of the closed unit disc with the
same number of points.  A homeomorphism `φ` of the disc that fixes the boundary circle and maps
`P` onto `Q` identifies everything that is built from `P` with what is built from `Q`:

* conjugation by `φ` maps the group of homeomorphisms of the disc with marked points `P` onto
  that of the disc with marked points `Q`, and isotopies through the first group to isotopies
  through the second;
* `φ` acts on the configuration spaces of pairs, and this action lifts to a homeomorphism of
  the covering spaces that commutes with the covering transformations, preserves the base
  points and exchanges the lifts of a homeomorphism and of its conjugate.

Consequently the homological representation of the braid group of the disc with marked points
`P` is faithful as soon as that of the disc with marked points `Q` is.  Such a `φ` always
exists, so faithfulness needs to be proved for the standard punctures only.

## Main definitions

* `Braid.IsPunctureMap P Q φ`: the homeomorphism `φ` fixes the circle and maps `P` onto `Q`.

## Main results

* `Braid.exists_isPunctureMap`: existence, when `P` and `Q` have the same number of points.
* `Braid.IsPunctureMap.exists_coverEquiv`: the homeomorphism of the covering spaces.
* `Braid.coverHomologyRep_injective_of_card_eq`: faithfulness of the representation for `Q`
  implies faithfulness for `P`.
* `Braid.coverHomologyRep_injective_of_standard`: the case of the standard punctures.
-/

open Metric CategoryTheory

namespace Braid

variable {P Q : Finset (Metric.ball (0 : ℂ) 1)}
  {φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- The homeomorphism `φ` of the closed unit disc carries the disc with marked points `P` to the
disc with marked points `Q`: it fixes every point of the boundary circle, and a point of the
disc belongs to `P` exactly when its image belongs to `Q`. -/
def IsPunctureMap (P Q : Finset (Metric.ball (0 : ℂ) 1))
    (φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) : Prop :=
  (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = z) ∧
    ∀ z : closedBall (0 : ℂ) 1, (φ z : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ punctures P

/-- The inverse of a homeomorphism that carries `P` to `Q` carries `Q` to `P`. -/
theorem IsPunctureMap.symm (hφ : IsPunctureMap P Q φ) : IsPunctureMap Q P φ.symm :=
  ⟨fun z hz => by rw [Homeomorph.symm_apply_eq, hφ.1 z hz],
    fun z => by rw [← hφ.2 (φ.symm z), Homeomorph.apply_symm_apply]⟩

/-- **Existence.**  Two sets of marked points with the same number of points are carried to
each other by a homeomorphism of the disc that fixes the boundary circle. -/
theorem exists_isPunctureMap (hcard : P.card = Q.card) : ∃ φ, IsPunctureMap P Q φ := by
  have hmem : ∀ (S : Finset (Metric.ball (0 : ℂ) 1)) (w : ℂ),
      w ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ w ∈ punctures S := by
    intro S w
    rw [Finset.mem_map]
    rfl
  have hnorm : ∀ (S : Finset (Metric.ball (0 : ℂ) 1)),
      ∀ w ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, ‖w‖ < 1 := by
    intro S w hw
    obtain ⟨p, -, rfl⟩ := (hmem S w).1 hw
    exact mem_ball_zero_iff.1 p.2
  obtain ⟨φ, hφ, hφ'⟩ := DiscHomogeneous.exists_homeo_image_eq
    (P.map ⟨Subtype.val, Subtype.val_injective⟩) (Q.map ⟨Subtype.val, Subtype.val_injective⟩)
    (hnorm P) (hnorm Q) (by rw [Finset.card_map, Finset.card_map, hcard])
  exact ⟨φ, hφ, fun z => by rw [← hmem, ← hmem, hφ']⟩

/-! ### Conjugation -/

/-- The conjugate by a homeomorphism that carries `P` to `Q` of a member of the group of the disc
with marked points `P` is a member of the group of the disc with marked points `Q`. -/
theorem IsPunctureMap.conj_mem (hφ : IsPunctureMap P Q φ)
    {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1} (hh : h ∈ discHomeoGroup P) :
    φ * h * φ⁻¹ ∈ discHomeoGroup Q := by
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · show φ (h (φ.symm z)) = z
    rw [hφ.symm.1 z hz, hh.1 z hz, hφ.1 z hz]
  · show (φ (h (φ.symm z)) : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ punctures Q
    rw [hφ.2, hh.2, hφ.symm.2]

/-- Conjugation by a homeomorphism that carries `P` to `Q` maps isotopies through the group of
the disc with marked points `P` to isotopies through the group of the disc with marked points
`Q`. -/
theorem IsPunctureMap.isotopicThrough_conj (hφ : IsPunctureMap P Q φ)
    {f g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (h : Homeomorph.IsotopicThrough (discHomeoGroup P) f g) :
    Homeomorph.IsotopicThrough (discHomeoGroup Q) (φ * f * φ⁻¹) (φ * g * φ⁻¹) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => φ (F (p.1, φ.symm p.2)), by fun_prop⟩,
    fun x => ?_, fun x => ?_, fun t => ?_⟩
  · show φ (F (0, φ.symm x)) = φ (f (φ.symm x))
    rw [h0]
  · show φ (F (1, φ.symm x)) = φ (g (φ.symm x))
    rw [h1]
  · obtain ⟨k, hk, hkF⟩ := hF t
    refine ⟨φ * k * φ⁻¹, hφ.conj_mem hk, fun x => ?_⟩
    show φ (k (φ.symm x)) = φ (F (t, φ.symm x))
    rw [hkF]

/-! ### The action on configurations -/

/-- A homeomorphism that carries `P` to `Q` maps ordered pairs of distinct unmarked points to
ordered pairs of distinct unmarked points. -/
theorem IsPunctureMap.orderedConfig_mem (hφ : IsPunctureMap P Q φ) (w : orderedConfig P) :
    (φ w.1.1, φ w.1.2) ∈ orderedConfig Q :=
  ⟨(hφ.2 w.1.1).not.2 w.2.1, (hφ.2 w.1.2).not.2 w.2.2.1, fun e => w.2.2.2 (φ.injective e)⟩

/-- The map of ordered pairs given by a homeomorphism that carries `P` to `Q`. -/
noncomputable def IsPunctureMap.orderedMap (hφ : IsPunctureMap P Q φ) :
    orderedConfig P → orderedConfig Q :=
  fun w => ⟨(φ w.1.1, φ w.1.2), hφ.orderedConfig_mem w⟩

/-- The map of ordered pairs is continuous. -/
theorem IsPunctureMap.continuous_orderedMap (hφ : IsPunctureMap P Q φ) :
    Continuous hφ.orderedMap := by
  unfold IsPunctureMap.orderedMap
  refine Continuous.subtype_mk ?_ _
  exact (φ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (φ.continuous.comp (continuous_snd.comp continuous_subtype_val))

/-- The map of ordered pairs respects the exchange of the two entries. -/
theorem IsPunctureMap.orderedMap_rel (hφ : IsPunctureMap P Q φ) {a b : orderedConfig P}
    (hab : swapRel P a b) : swapRel Q (hφ.orderedMap a) (hφ.orderedMap b) := by
  rcases hab with hab | hab
  · exact Or.inl (by simp [IsPunctureMap.orderedMap, hab])
  · exact Or.inr (by simp [IsPunctureMap.orderedMap, hab])

/-- The map of configuration spaces given by a homeomorphism `φ` that carries `P` to `Q`: the
unordered pair `{x, y}` goes to `{φ x, φ y}`. -/
noncomputable def IsPunctureMap.configMap (hφ : IsPunctureMap P Q φ) :
    PairConfig P → PairConfig Q :=
  Quotient.map hφ.orderedMap fun _ _ hab => hφ.orderedMap_rel hab

/-- The map of configuration spaces is continuous. -/
theorem IsPunctureMap.continuous_configMap (hφ : IsPunctureMap P Q φ) :
    Continuous hφ.configMap :=
  Continuous.quotient_map' hφ.continuous_orderedMap _

/-- The maps of configuration spaces given by a homeomorphism and by its inverse are inverse to
each other. -/
theorem IsPunctureMap.configMap_symm_configMap (hφ : IsPunctureMap P Q φ) (c : PairConfig P) :
    hφ.symm.configMap (hφ.configMap c) = c := by
  induction c using Quotient.inductionOn with
  | _ w =>
    refine Quotient.sound (Or.inl ?_)
    simp [IsPunctureMap.orderedMap]

/-- The maps of configuration spaces given by the inverse of a homeomorphism and by the
homeomorphism are inverse to each other. -/
theorem IsPunctureMap.configMap_configMap_symm (hφ : IsPunctureMap P Q φ) (c : PairConfig Q) :
    hφ.configMap (hφ.symm.configMap c) = c := by
  induction c using Quotient.inductionOn with
  | _ w =>
    refine Quotient.sound (Or.inl ?_)
    simp [IsPunctureMap.orderedMap]

/-- The map of configuration spaces exchanges the action of a homeomorphism of the disc with
marked points `P` and the action of its conjugate. -/
theorem IsPunctureMap.configMap_map (hφ : IsPunctureMap P Q φ) (h : discHomeoGroup P)
    (h' : discHomeoGroup Q) (hh' : ∀ z, h'.1 (φ z) = φ (h.1 z)) (c : PairConfig P) :
    hφ.configMap (PairConfig.map P h c) = PairConfig.map Q h' (hφ.configMap c) := by
  induction c using Quotient.inductionOn with
  | _ w =>
    refine Quotient.sound (Or.inl ?_)
    simp [IsPunctureMap.orderedMap, orderedConfigMap, hh']

/-- The map of configuration spaces preserves the base points. -/
theorem IsPunctureMap.configMap_base (hφ : IsPunctureMap P Q φ) :
    hφ.configMap (PairConfig.base P) = PairConfig.base Q := by
  refine Quotient.sound (Or.inl ?_)
  exact Prod.ext (hφ.1 _ norm_baseWest) (hφ.1 _ norm_baseEast)

/-! ### The lift to the covering spaces -/

/-- A homeomorphism that carries `P` to `Q` maps the marked points `P` bijectively onto the
marked points `Q`, so a product over `Q` may be taken over `P` instead. -/
theorem IsPunctureMap.prod_apply_punctureIncl (hφ : IsPunctureMap P Q φ)
    (g : closedBall (0 : ℂ) 1 → ℂ) :
    ∏ p ∈ P, g (φ (punctureIncl p)) = ∏ q ∈ Q, g (punctureIncl q) := by
  have hmap : (P.map ⟨punctureIncl, punctureIncl_injective⟩).map φ.toEquiv.toEmbedding =
      Q.map ⟨punctureIncl, punctureIncl_injective⟩ := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Homeomorph.coe_toEquiv,
      exists_exists_and_eq_and]
    rw [exists_punctureIncl_eq_iff Q]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hφ.2 _).2 ⟨p, hp, rfl⟩
    · intro hz
      have hz' : ((φ.symm z : closedBall (0 : ℂ) 1) : ℂ) ∈ punctures P := by
        rw [← hφ.2, Homeomorph.apply_symm_apply]
        exact hz
      obtain ⟨p, hp, hpz⟩ := (exists_punctureIncl_eq_iff P _).2 hz'
      exact ⟨p, hp, by rw [hpz, Homeomorph.apply_symm_apply]⟩
  calc ∏ p ∈ P, g (φ (punctureIncl p))
      = ∏ z ∈ (P.map ⟨punctureIncl, punctureIncl_injective⟩).map φ.toEquiv.toEmbedding,
          g z := by
        rw [Finset.prod_map, Finset.prod_map]
        rfl
    _ = ∏ q ∈ Q, g (punctureIncl q) := by
        rw [hmap, Finset.prod_map]
        rfl

/-- At a stage of a family of maps of the disc that is a homeomorphism `φ` carrying `P` to `Q`,
the moved product for `P` is the product function for `Q` at the image configuration. -/
theorem IsPunctureMap.movedProd_eq (hφ : IsPunctureMap P Q φ)
    {J : unitInterval × closedBall (0 : ℂ) 1 → ℂ} (s : unitInterval)
    (hJ : ∀ z, J (s, z) = φ z) (c : PairConfig P) :
    movedProd P J (s, c) = PairConfig.punctureProd Q (hφ.configMap c) := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show (∏ p ∈ P, ((J (s, w.1.1) - J (s, punctureIncl p)) *
      (J (s, w.1.2) - J (s, punctureIncl p)))) =
      ∏ q ∈ Q, ((((φ w.1.1 : closedBall (0 : ℂ) 1) : ℂ) - (q : ℂ)) *
        (((φ w.1.2 : closedBall (0 : ℂ) 1) : ℂ) - (q : ℂ)))
    simp only [hJ]
    exact hφ.prod_apply_punctureIncl fun z =>
      (((φ w.1.1 : closedBall (0 : ℂ) 1) : ℂ) - (z : ℂ)) *
        (((φ w.1.2 : closedBall (0 : ℂ) 1) : ℂ) - (z : ℂ))

/-- At a stage of a family of maps of the disc that is a homeomorphism `φ` carrying `P` to `Q`,
the moved squared difference for `P` is the squared difference for `Q` at the image
configuration. -/
theorem IsPunctureMap.movedSep_eq (hφ : IsPunctureMap P Q φ)
    {J : unitInterval × closedBall (0 : ℂ) 1 → ℂ} (s : unitInterval)
    (hJ : ∀ z, J (s, z) = φ z) (c : PairConfig P) :
    movedSep P J (s, c) = PairConfig.sepSq Q (hφ.configMap c) := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show (J (s, w.1.1) - J (s, w.1.2)) ^ 2 =
      (((φ w.1.1 : closedBall (0 : ℂ) 1) : ℂ) - ((φ w.1.2 : closedBall (0 : ℂ) 1) : ℂ)) ^ 2
    simp only [hJ]

/-- **The lift of a change of marked points.**  The map of configuration spaces given by a
homeomorphism that carries `P` to `Q` is covered by a continuous map of the covering spaces
that commutes with the covering transformations and preserves the base points.  As for the
lift of a member of the group of the punctured disc, the two logarithms are continued along the
Alexander isotopy from the identity to the homeomorphism. -/
theorem IsPunctureMap.exists_coverMap (hφ : IsPunctureMap P Q φ) :
    ∃ Φ : LKCover P → LKCover Q, Continuous Φ ∧
      (∀ x, LKCover.proj Q (Φ x) = hφ.configMap (LKCover.proj P x)) ∧
      (∀ a x, Φ (LKCover.deck P a x) = LKCover.deck Q a (Φ x)) ∧
      Φ (LKCover.base P) = LKCover.base Q := by
  obtain ⟨A, hA0, hA1, hAhomeo, -⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one φ hφ.1
  let J : unitInterval × closedBall (0 : ℂ) 1 → ℂ := fun q => (A q : ℂ)
  have hJ : Continuous J := continuous_subtype_val.comp A.continuous
  have hinj : ∀ s, Function.Injective fun z => J (s, z) := fun s z z' hzz' =>
    (hAhomeo s).injective (Subtype.ext hzz')
  have h0 : ∀ z : closedBall (0 : ℂ) 1, J (0, z) = z := fun z => congrArg Subtype.val (hA0 z)
  have h1 : ∀ z, J (1, z) = φ z := fun z => congrArg Subtype.val (hA1 z)
  obtain ⟨U, V, hU, hV, hUexp, hVexp, -, -, hUdeck, hVdeck⟩ :=
    exists_logs_of_family (P := P) hJ hinj h0
  have hUexp' : ∀ x, Complex.exp (U (1, x)) =
      PairConfig.punctureProd Q (hφ.configMap (LKCover.proj P x)) := fun x => by
    rw [hUexp, hφ.movedProd_eq 1 h1]
  have hVexp' : ∀ x, Complex.exp (V (1, x)) =
      PairConfig.sepSq Q (hφ.configMap (LKCover.proj P x)) := fun x => by
    rw [hVexp, hφ.movedSep_eq 1 h1]
  have hκa : Complex.exp (U (1, LKCover.base P) - (LKCover.base Q).1.2.1) = 1 := by
    rw [Complex.exp_sub, hUexp', (LKCover.base Q).2.1]
    show PairConfig.punctureProd Q (hφ.configMap (PairConfig.base P)) /
      PairConfig.punctureProd Q (PairConfig.base Q) = 1
    rw [hφ.configMap_base, div_self (PairConfig.punctureProd_ne_zero Q _)]
  have hκb : Complex.exp (V (1, LKCover.base P) - (LKCover.base Q).1.2.2) = 1 := by
    rw [Complex.exp_sub, hVexp', (LKCover.base Q).2.2]
    show PairConfig.sepSq Q (hφ.configMap (PairConfig.base P)) /
      PairConfig.sepSq Q (PairConfig.base Q) = 1
    rw [hφ.configMap_base, div_self (PairConfig.sepSq_ne_zero Q _)]
  refine ⟨fun x => ⟨(hφ.configMap (LKCover.proj P x),
      U (1, x) - (U (1, LKCover.base P) - (LKCover.base Q).1.2.1),
      V (1, x) - (V (1, LKCover.base P) - (LKCover.base Q).1.2.2)), ?_, ?_⟩,
    ?_, fun x => rfl, ?_, ?_⟩
  · show Complex.exp (U (1, x) - (U (1, LKCover.base P) - (LKCover.base Q).1.2.1)) = _
    rw [Complex.exp_sub, hκa, div_one, hUexp']
  · show Complex.exp (V (1, x) - (V (1, LKCover.base P) - (LKCover.base Q).1.2.2)) = _
    rw [Complex.exp_sub, hκb, div_one, hVexp']
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun x : LKCover P => ((1 : unitInterval), x) :=
      continuous_const.prodMk continuous_id
    exact ((hφ.continuous_configMap.comp (LKCover.continuous_proj P)).prodMk
      (((hU.comp hc).sub continuous_const).prodMk ((hV.comp hc).sub continuous_const)))
  · intro a x
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show U (1, LKCover.deck P a x) - (U (1, LKCover.base P) - (LKCover.base Q).1.2.1) =
        U (1, x) - (U (1, LKCover.base P) - (LKCover.base Q).1.2.1) +
          ((Multiplicative.toAdd a).1 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hUdeck]
      ring
    · show V (1, LKCover.deck P a x) - (V (1, LKCover.base P) - (LKCover.base Q).1.2.2) =
        V (1, x) - (V (1, LKCover.base P) - (LKCover.base Q).1.2.2) +
          ((Multiplicative.toAdd a).2 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hVdeck]
      ring
  · apply Subtype.ext
    refine Prod.ext hφ.configMap_base (Prod.ext ?_ ?_)
    · show U (1, LKCover.base P) - (U (1, LKCover.base P) - (LKCover.base Q).1.2.1) =
        (LKCover.base Q).1.2.1
      ring
    · show V (1, LKCover.base P) - (V (1, LKCover.base P) - (LKCover.base Q).1.2.2) =
        (LKCover.base Q).1.2.2
      ring

/-- **The covering spaces for two sets of marked points.**  The map of configuration spaces
given by a homeomorphism that carries `P` to `Q` is covered by a homeomorphism of the covering
spaces that commutes with the covering transformations and preserves the base points. -/
theorem IsPunctureMap.exists_coverEquiv (hφ : IsPunctureMap P Q φ) :
    ∃ E : LKCover P ≃ₜ LKCover Q,
      (∀ x, LKCover.proj Q (E x) = hφ.configMap (LKCover.proj P x)) ∧
      (∀ a x, E (LKCover.deck P a x) = LKCover.deck Q a (E x)) ∧
      E (LKCover.base P) = LKCover.base Q := by
  obtain ⟨Φ, hΦ, hΦproj, hΦdeck, hΦbase⟩ := hφ.exists_coverMap
  obtain ⟨Ψ, hΨ, hΨproj, hΨdeck, hΨbase⟩ := hφ.symm.exists_coverMap
  have hΨΦ : Ψ ∘ Φ = id :=
    LKCover.eq_of_proj_eq P (hΨ.comp hΦ) continuous_id
      (fun x => by
        show LKCover.proj P (Ψ (Φ x)) = LKCover.proj P x
        rw [hΨproj, hΦproj, hφ.configMap_symm_configMap])
      (fun a x => by
        show Ψ (Φ (LKCover.deck P a x)) = LKCover.deck P a (Ψ (Φ x))
        rw [hΦdeck, hΨdeck])
      (fun a x => rfl)
      (by
        show Ψ (Φ (LKCover.base P)) = LKCover.base P
        rw [hΦbase, hΨbase])
  have hΦΨ : Φ ∘ Ψ = id :=
    LKCover.eq_of_proj_eq Q (hΦ.comp hΨ) continuous_id
      (fun x => by
        show LKCover.proj Q (Φ (Ψ x)) = LKCover.proj Q x
        rw [hΦproj, hΨproj, hφ.configMap_configMap_symm])
      (fun a x => by
        show Φ (Ψ (LKCover.deck Q a x)) = LKCover.deck Q a (Φ (Ψ x))
        rw [hΨdeck, hΦdeck])
      (fun a x => rfl)
      (by
        show Φ (Ψ (LKCover.base Q)) = LKCover.base Q
        rw [hΨbase, hΦbase])
  exact ⟨{ toFun := Φ
           invFun := Ψ
           left_inv := congrFun hΨΦ
           right_inv := congrFun hΦΨ
           continuous_toFun := hΦ
           continuous_invFun := hΨ }, hΦproj, hΦdeck, hΦbase⟩

/-- A homeomorphism of the covering spaces that covers a change of marked points, commutes with
the covering transformations and preserves the base points exchanges the lift of a member `h` of
the group of the disc with marked points `P` and the lift of its conjugate `h'`. -/
theorem IsPunctureMap.coverEquiv_lift (hφ : IsPunctureMap P Q φ) {E : LKCover P ≃ₜ LKCover Q}
    (hproj : ∀ x, LKCover.proj Q (E x) = hφ.configMap (LKCover.proj P x))
    (hdeck : ∀ a x, E (LKCover.deck P a x) = LKCover.deck Q a (E x))
    (hbase : E (LKCover.base P) = LKCover.base Q) (h : discHomeoGroup P)
    (h' : discHomeoGroup Q) (hh' : ∀ z, h'.1 (φ z) = φ (h.1 z)) (x : LKCover P) :
    E (LKCover.lift P h x) = LKCover.lift Q h' (E x) := by
  have hF : LKCover.IsLift Q h' fun y => E (LKCover.lift P h (E.symm y)) := by
    refine ⟨E.continuous.comp ((LKCover.lift P h).continuous.comp E.symm.continuous),
      fun y => ?_, fun a y => ?_, ?_⟩
    · have h1 : LKCover.proj P (LKCover.lift P h (E.symm y)) =
          PairConfig.map P h (LKCover.proj P (E.symm y)) :=
        (LKCover.isLift_liftFun P h).2.1 _
      rw [hproj, h1, hφ.configMap_map h h' hh', ← hproj, Homeomorph.apply_symm_apply]
    · have h1 : E.symm (LKCover.deck Q a y) = LKCover.deck P a (E.symm y) := by
        rw [Homeomorph.symm_apply_eq, hdeck, Homeomorph.apply_symm_apply]
      show E (LKCover.lift P h (E.symm (LKCover.deck Q a y))) =
        LKCover.deck Q a (E (LKCover.lift P h (E.symm y)))
      rw [h1, LKCover.lift_deck, hdeck]
    · have h1 : E.symm (LKCover.base Q) = LKCover.base P := by
        rw [Homeomorph.symm_apply_eq, hbase]
      have h2 : LKCover.lift P h (LKCover.base P) = LKCover.base P :=
        (LKCover.isLift_liftFun P h).2.2.2
      show E (LKCover.lift P h (E.symm (LKCover.base Q))) = LKCover.base Q
      rw [h1, h2, hbase]
  have h3 := congrFun (hF.unique (LKCover.isLift_liftFun Q h')) (E x)
  simp only [Homeomorph.symm_apply_apply] at h3
  exact h3

/-! ### Faithfulness -/

/-- If two self-maps of the cover for `P` induce the same map on homology, so do their
conjugates by a homeomorphism onto the cover for `Q`. -/
theorem coverHomologyMap_eq_of_conj (R : Type) [CommRing R] (k : ℕ)
    (E : LKCover P ≃ₜ LKCover Q) {f₁ f₂ : C(LKCover P, LKCover P)}
    {g₁ g₂ : C(LKCover Q, LKCover Q)} (h₁ : ∀ x, E (f₁ x) = g₁ (E x))
    (h₂ : ∀ x, E (f₂ x) = g₂ (E x))
    (hf : coverHomologyMap P R k f₁ = coverHomologyMap P R k f₂) :
    coverHomologyMap Q R k g₁ = coverHomologyMap Q R k g₂ := by
  have key : ∀ (f : C(LKCover P, LKCover P)) (g : C(LKCover Q, LKCover Q)),
      (∀ x, E (f x) = g (E x)) →
      TopCat.ofHom g = TopCat.ofHom (E.symm : C(LKCover Q, LKCover P)) ≫ TopCat.ofHom f ≫
        TopCat.ofHom (E : C(LKCover P, LKCover Q)) := by
    intro f g h
    ext y
    show g y = E (f (E.symm y))
    rw [h, Homeomorph.apply_symm_apply]
  unfold coverHomologyMap at hf ⊢
  have hf' := ModuleCat.hom_ext hf
  rw [key f₁ g₁ h₁, key f₂ g₂ h₂, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, hf']

/-- **Faithfulness does not depend on the place of the marked points.**  If a homeomorphism of
the disc that fixes the boundary circle carries the marked points `P` to the marked points `Q`,
and the homological representation of the braid group of the disc with marked points `Q` is
faithful, then so is that of the braid group of the disc with marked points `P`. -/
theorem IsPunctureMap.coverHomologyRep_injective (hφ : IsPunctureMap P Q φ) (k : ℕ)
    (hQ : Function.Injective (coverHomologyRep Q k)) :
    Function.Injective (coverHomologyRep P k) := by
  obtain ⟨E, hEproj, hEdeck, hEbase⟩ := hφ.exists_coverEquiv
  intro g₁ g₂ hg
  obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective g₁
  obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective g₂
  let h₁' : discHomeoGroup Q := ⟨φ * h₁.1 * φ⁻¹, hφ.conj_mem h₁.2⟩
  let h₂' : discHomeoGroup Q := ⟨φ * h₂.1 * φ⁻¹, hφ.conj_mem h₂.2⟩
  have hc₁ : ∀ z, h₁'.1 (φ z) = φ (h₁.1 z) := fun z => by
    show φ (h₁.1 (φ.symm (φ z))) = _
    rw [Homeomorph.symm_apply_apply]
  have hc₂ : ∀ z, h₂'.1 (φ z) = φ (h₂.1 z) := fun z => by
    show φ (h₂.1 (φ.symm (φ z))) = _
    rw [Homeomorph.symm_apply_apply]
  -- the two lifts induce the same map on the homology of the cover for `P`
  have hmap : coverHomologyMap P ℤ k (LKCover.lift P h₁ : LKCover P ≃ₜ LKCover P) =
      coverHomologyMap P ℤ k (LKCover.lift P h₂ : LKCover P ≃ₜ LKCover P) := by
    have h := congrArg (fun u : LinearMap.GeneralLinearGroup
      (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (coverHomology P k) => u.val) hg
    ext v
    exact LinearMap.congr_fun h v
  -- hence so do the lifts of the conjugates on the homology of the cover for `Q`
  have hmap' := coverHomologyMap_eq_of_conj ℤ k E
    (g₁ := ((LKCover.lift Q h₁' : LKCover Q ≃ₜ LKCover Q) : C(LKCover Q, LKCover Q)))
    (g₂ := ((LKCover.lift Q h₂' : LKCover Q ≃ₜ LKCover Q) : C(LKCover Q, LKCover Q)))
    (fun x => hφ.coverEquiv_lift hEproj hEdeck hEbase h₁ h₁' hc₁ x)
    (fun x => hφ.coverEquiv_lift hEproj hEdeck hEbase h₂ h₂' hc₂ x) hmap
  have hrep : coverHomologyRep Q k (QuotientGroup.mk h₁') =
      coverHomologyRep Q k (QuotientGroup.mk h₂') := by
    apply Units.ext
    ext v
    exact LinearMap.congr_fun hmap' v
  have hiso := Homeomorph.mk_eq_mk_iff_isotopicThrough.1 (hQ hrep)
  have hback := hφ.symm.isotopicThrough_conj hiso
  refine Homeomorph.mk_eq_mk_iff_isotopicThrough.2 ?_
  have e₁ : φ.symm * (φ * h₁.1 * φ⁻¹) * φ.symm⁻¹ = h₁.1 := by
    ext z
    simp
  have e₂ : φ.symm * (φ * h₂.1 * φ⁻¹) * φ.symm⁻¹ = h₂.1 := by
    ext z
    simp
  rw [e₁, e₂] at hback
  exact hback

/-- **Faithfulness depends only on the number of marked points.**  If the homological
representation of the braid group of the disc with marked points `Q` is faithful, then so is
that of the braid group of the disc with any set `P` of as many marked points. -/
theorem coverHomologyRep_injective_of_card_eq (hcard : P.card = Q.card) (k : ℕ)
    (hQ : Function.Injective (coverHomologyRep Q k)) :
    Function.Injective (coverHomologyRep P k) := by
  obtain ⟨φ, hφ⟩ := exists_isPunctureMap hcard
  exact hφ.coverHomologyRep_injective k hQ

/-- There are exactly `n` standard punctures. -/
theorem standardPunctures_card (n : ℕ) : (standardPunctures n).card = n := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinj : Function.Injective fun j : Fin n => (standardCoord n j : ℂ) := by
    intro j k h
    have h1 : standardCoord n j = standardCoord n k := Complex.ofReal_injective h
    unfold standardCoord at h1
    rw [div_left_inj' hn.ne'] at h1
    have h2 : (j : ℝ) = (k : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h2)
  let p : Fin n → Metric.ball (0 : ℂ) 1 := fun j =>
    ⟨(standardCoord n j : ℂ), by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_standardCoord_lt j.isLt⟩
  have hp : Function.Injective p := fun j k h => hinj (congrArg Subtype.val h)
  have hmap : standardPunctures n = Finset.univ.map ⟨p, hp⟩ := by
    ext q
    rw [standardPunctures, Set.Finite.mem_toFinset, Finset.mem_map]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, Finset.mem_univ j, Subtype.ext hj⟩
    · rintro ⟨j, -, rfl⟩
      exact ⟨j, rfl⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Reduction to the standard punctures.**  If the homological representation of the braid
group of the disc with `n` standard punctures is faithful, where `n` is the number of points of
`P`, then the homological representation of the braid group of the disc with marked points `P`
is faithful. -/
theorem coverHomologyRep_injective_of_standard (P : Finset (Metric.ball (0 : ℂ) 1)) (k : ℕ)
    (h : Function.Injective (coverHomologyRep (standardPunctures P.card) k)) :
    Function.Injective (coverHomologyRep P k) :=
  coverHomologyRep_injective_of_card_eq (standardPunctures_card P.card).symm k h

end Braid
