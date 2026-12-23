import Canon.Lemmas.CobordismProgram.Realization.ProdInterval
import Canon.Lemmas.CobordismProgram.SequentialTelescope
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Topology.CompactOpen

/-!
# Realized mapping cylinders

The realization of the mapping cylinder of a map `j : A ⟶ X` has a height, `0` on the free end
`|A|` and `1` on `|X|`. Squeezing the lower half of the
cylinder moves it onto the free end, fixes it and never raises the height.

## Main definitions

* `CobordismProgram.Realization.cylinder`: the mapping cylinder.
* `CobordismProgram.Realization.cylinder.squeeze`: the deformation of its realization.

## Main results

* `CobordismProgram.Realization.cylinder.squeeze_one_mem`: the lower half ends on the free end.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open HigherCat

namespace CobordismProgram.Realization

/-- A point of a pushout of spaces comes from one of the two legs. -/
theorem exists_eq_or_exists_eq_of_isPushout {A B C P : TopCat.{0}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ P} {k : C ⟶ P} (sq : IsPushout f g h k) (p : P) :
    (∃ b, h b = p) ∨ ∃ c, k c = p :=
  Types.eq_or_eq_of_isPushout (sq.map (forget TopCat)) p

/-- The realization of a pushout is a pushout. -/
theorem isPushout_toTop_map {A B C P : SSet.{0}} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ P}
    {k : C ⟶ P} (sq : IsPushout f g h k) :
    IsPushout (toTop.map f) (toTop.map g) (toTop.map h) (toTop.map k) :=
  sq.map toTop

variable {A X : SSet.{0}} (j : A ⟶ X)

/-- The mapping cylinder of a map: the cylinder on the source glued to the target at `1`. -/
noncomputable abbrev cylinder : SSet.{0} :=
  pushout (ι₁ : A ⟶ A ⊗ Δ[1]) j

namespace cylinder

/-- The cylinder on the source. -/
noncomputable abbrev body : A ⊗ Δ[1] ⟶ cylinder j :=
  pushout.inl _ _

/-- The target at the top. -/
noncomputable abbrev top : X ⟶ cylinder j :=
  pushout.inr _ _

/-- The free end of the mapping cylinder. -/
noncomputable def start : A ⟶ cylinder j :=
  ι₀ ≫ body j

/-- The retraction onto the target. -/
noncomputable def retr : cylinder j ⟶ X :=
  pushout.desc (fst _ _ ≫ j) (𝟙 X) (by rw [ι₁_fst_assoc, Category.comp_id])

/-- The free end retracts by the map. -/
theorem start_retr : start j ≫ retr j = j := by
  rw [start, retr, Category.assoc, pushout.inl_desc, ι₀_fst_assoc]

/-- The retraction is a weak equivalence. -/
theorem isWeakEquivalence_retr : IsWeakEquivalence (retr j) := by
  have h : SSet.anodyneExtensions (top j) :=
    MorphismProperty.of_isPushout (IsPushout.of_hasPushout _ _).flip (anodyne_ι₁ A)
  refine (IsWeakEquivalence.of_anodyneExtensions h).of_comp_left ?_
  rw [show top j ≫ retr j = 𝟙 X from pushout.inr_desc _ _ _]
  exact isWeakEquivalence_id X

open Classical in
/-- The free end is embedded. -/
instance mono_start : Mono (start j) := by
  have (k : SimplexCategoryᵒᵖ) : Mono ((start j).app k) := by
    refine (mono_iff_injective _).2 fun a b h => ?_
    have sq := (IsPushout.of_hasPushout (ι₁ : A ⟶ A ⊗ Δ[1]) j).map
      ((evaluation _ (Type)).obj k)
    let r : (A ⊗ Δ[1]).obj k → Option (A.obj k) := fun p =>
      if p.2 = SSet.stdSimplex.const 1 0 k then some p.1 else none
    have hne : (SSet.stdSimplex.const 1 1 k : (Δ[1] : SSet.{0}).obj k) ≠
        SSet.stdSimplex.const 1 0 k := fun e =>
      absurd (congrArg (fun q : (Δ[1] : SSet.{0}).obj k => SSet.stdSimplex.asOrderHom q 0) e)
        (show (1 : Fin 2) ≠ 0 by decide)
    let d := sq.desc (W := Option (A.obj k)) (↾r) (↾fun _ => none) (by
      refine ConcreteCategory.hom_ext _ _ fun a => ?_
      exact if_neg hne)
    have hd (a : A.obj k) : d ((start j).app k a) = some a := by
      refine (ConcreteCategory.congr_hom (sq.inl_desc _ _ _)
        ((ι₀ : A ⟶ A ⊗ Δ[1]).app k a)).trans ?_
      exact if_pos rfl
    exact Option.some.inj ((hd a).symm.trans ((congrArg d h).trans (hd b)))
  exact NatTrans.mono_of_mono_app _

/-- The defining square of the realized mapping cylinder. -/
theorem isPushout_toTop :
    IsPushout (toTop.map (ι₁ : A ⟶ A ⊗ Δ[1])) (toTop.map j) (toTop.map (body j))
      (toTop.map (top j)) :=
  isPushout_toTop_map (IsPushout.of_hasPushout _ _)

/-- The height of a point of the realized mapping cylinder. -/
noncomputable def level : toTop.obj (cylinder j) ⟶ TopCat.of ℝ :=
  (isPushout_toTop j).desc
    (TopCat.ofHom ((⟨Subtype.val, continuous_subtype_val⟩ : C(unitInterval, ℝ)).comp
      (Realization.height A)))
    (TopCat.ofHom (ContinuousMap.const _ 1)) (by
      ext p
      exact congrArg Subtype.val (height_ι₁ p))

/-- The height on the body. -/
theorem level_body (q : |A ⊗ Δ[1]|) :
    level j (toTop.map (body j) q) = (Realization.height A q : ℝ) :=
  ConcreteCategory.congr_hom ((isPushout_toTop j).inl_desc _ _ _) q

/-- The height on the top. -/
theorem level_top (x : |X|) : level j (toTop.map (top j) x) = 1 :=
  ConcreteCategory.congr_hom ((isPushout_toTop j).inr_desc _ _ _) x

/-- The height of the free end. -/
theorem level_start (a : |A|) : level j (toTop.map (start j) a) = 0 := by
  rw [start, Functor.map_comp, ConcreteCategory.comp_apply, level_body, height_ι₀]
  rfl

/-- Every point comes from the body or from the top. -/
theorem exists_eq (p : |cylinder j|) :
    (∃ q, toTop.map (body j) q = p) ∨ ∃ x, toTop.map (top j) x = p :=
  exists_eq_or_exists_eq_of_isPushout (isPushout_toTop j) p

/-- The height is nonnegative. -/
theorem level_nonneg (p : |cylinder j|) : (0 : ℝ) ≤ level j p := by
  obtain ⟨q, rfl⟩ | ⟨x, rfl⟩ := exists_eq j p
  · rw [level_body]
    exact (Realization.height A q).2.1
  · rw [level_top]
    exact zero_le_one

/-- The squeezed height `max((1 - s)t, (1 + s)t - s)`. -/
noncomputable def squeezeTime : C(unitInterval × unitInterval, unitInterval) :=
  ⟨fun p => Set.projIcc 0 1 zero_le_one
    (max ((1 - (p.1 : ℝ)) * p.2) ((1 + (p.1 : ℝ)) * p.2 - p.1)), by fun_prop⟩

/-- The squeezed height is as defined. -/
theorem coe_squeezeTime (s t : unitInterval) :
    (squeezeTime (s, t) : ℝ) = max ((1 - (s : ℝ)) * t) ((1 + (s : ℝ)) * t - s) := by
  refine congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨?_, ?_⟩)
  · exact le_max_of_le_left (mul_nonneg (sub_nonneg.2 s.2.2) t.2.1)
  · have h := mul_nonneg s.2.1 (sub_nonneg.2 t.2.2)
    have h' := mul_nonneg s.2.1 t.2.1
    exact max_le (by linarith [t.2.2]) (by linarith [t.2.2])

/-- Squeezing does not raise the height. -/
theorem squeezeTime_le (s t : unitInterval) : (squeezeTime (s, t) : ℝ) ≤ t := by
  rw [coe_squeezeTime]
  have h := mul_nonneg s.2.1 (sub_nonneg.2 t.2.2)
  have h' := mul_nonneg s.2.1 t.2.1
  exact max_le (by linarith) (by linarith)

/-- Squeezing fixes the top. -/
theorem squeezeTime_one (s : unitInterval) : squeezeTime (s, 1) = 1 := by
  apply Subtype.ext
  rw [coe_squeezeTime]
  have := s.2.1
  simp [this]

/-- Squeezing fixes the free end. -/
theorem squeezeTime_zero (s : unitInterval) : squeezeTime (s, 0) = 0 := by
  apply Subtype.ext
  rw [coe_squeezeTime]
  simpa using s.2.1

/-- Squeezing starts at the identity. -/
theorem squeezeTime_start (t : unitInterval) : squeezeTime (0, t) = t := by
  apply Subtype.ext
  rw [coe_squeezeTime]
  simp

/-- The squeezed height of a point of the lower half ends at zero. -/
theorem squeezeTime_end {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) : squeezeTime (1, t) = 0 := by
  apply Subtype.ext
  rw [coe_squeezeTime]
  simp only [Set.Icc.coe_one, sub_self, zero_mul, Set.Icc.coe_zero]
  exact max_eq_left (by linarith)

/-- Squeezing a cylinder. -/
noncomputable def squeezeBody : C(|A ⊗ Δ[1]|, C(unitInterval, |cylinder j|)) :=
  ContinuousMap.curry ((toTop.map (body j)).hom.comp
    ((⟨(prodInterval A).symm, (prodInterval A).symm.continuous⟩ :
      C(|A| × unitInterval, |A ⊗ Δ[1]|)).comp
      ⟨fun p => (base A p.1, squeezeTime (p.2, Realization.height A p.1)), by fun_prop⟩))

/-- Squeezing the lower half of the realized mapping cylinder onto the free end. -/
noncomputable def squeeze :
    toTop.obj (cylinder j) ⟶ TopCat.of C(unitInterval, |cylinder j|) :=
  (isPushout_toTop j).desc (TopCat.ofHom (squeezeBody j))
    (TopCat.ofHom (ContinuousMap.const'.comp (toTop.map (top j)).hom)) (by
      ext a s
      change toTop.map (body j) ((prodInterval A).symm
        (base A (toTop.map ι₁ a), squeezeTime (s, Realization.height A (toTop.map ι₁ a)))) =
          toTop.map (top j) (toTop.map j a)
      rw [base_ι₁, height_ι₁, squeezeTime_one, prodInterval_symm_one]
      exact ConcreteCategory.congr_hom (isPushout_toTop j).w a)

/-- Squeezing on the body. -/
theorem squeeze_body (q : |A ⊗ Δ[1]|) (s : unitInterval) :
    (squeeze j (toTop.map (body j) q) : C(unitInterval, |cylinder j|)) s =
      toTop.map (body j) ((prodInterval A).symm
      (base A q, squeezeTime (s, Realization.height A q))) :=
  ContinuousMap.congr_fun (show (squeeze j (toTop.map (body j) q) : C(unitInterval, |cylinder j|)) =
    squeezeBody j q from ConcreteCategory.congr_hom ((isPushout_toTop j).inl_desc _ _ _) q) s

/-- Squeezing fixes the top. -/
theorem squeeze_top (x : |X|) (s : unitInterval) :
    (squeeze j (toTop.map (top j) x) : C(unitInterval, |cylinder j|)) s = toTop.map (top j) x :=
  ContinuousMap.congr_fun (show (squeeze j (toTop.map (top j) x) : C(unitInterval, |cylinder j|)) =
    ContinuousMap.const _ (toTop.map (top j) x) from
      ConcreteCategory.congr_hom ((isPushout_toTop j).inr_desc _ _ _) x) s

/-- Squeezing starts at the identity. -/
theorem squeeze_zero (p : |cylinder j|) : squeeze j p 0 = p := by
  obtain ⟨q, rfl⟩ | ⟨x, rfl⟩ := exists_eq j p
  · rw [squeeze_body, squeezeTime_start]
    exact congrArg _ ((prodInterval A).symm_apply_apply q)
  · exact squeeze_top j x 0

/-- Squeezing fixes the free end. -/
theorem squeeze_start (a : |A|) (s : unitInterval) :
    squeeze j (toTop.map (start j) a) s = toTop.map (start j) a := by
  rw [start, Functor.map_comp, ConcreteCategory.comp_apply, squeeze_body, base_ι₀, height_ι₀,
    squeezeTime_zero, prodInterval_symm_zero]

/-- Squeezing does not raise the height. -/
theorem level_squeeze_le (p : |cylinder j|) (s : unitInterval) :
    (level j (squeeze j p s) : ℝ) ≤ level j p := by
  obtain ⟨q, rfl⟩ | ⟨x, rfl⟩ := exists_eq j p
  · rw [squeeze_body, level_body, level_body]
    refine le_trans (le_of_eq (congrArg Subtype.val ?_)) (squeezeTime_le s _)
    exact congrArg Prod.snd ((prodInterval A).apply_symm_apply _)
  · rw [squeeze_top]

/-- The lower half ends on the free end. -/
theorem squeeze_one_mem {p : |cylinder j|} (hp : (level j p : ℝ) ≤ 1 / 2) :
    squeeze j p 1 ∈ Set.range (toTop.map (start j)) := by
  obtain ⟨q, rfl⟩ | ⟨x, rfl⟩ := exists_eq j p
  · rw [level_body] at hp
    refine ⟨base A q, ?_⟩
    rw [squeeze_body, squeezeTime_end hp, prodInterval_symm_zero, start, Functor.map_comp,
      ConcreteCategory.comp_apply]
  · rw [level_top] at hp
    norm_num at hp

end cylinder

end CobordismProgram.Realization
