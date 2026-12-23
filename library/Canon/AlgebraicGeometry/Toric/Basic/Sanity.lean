import Canon.AlgebraicGeometry.Toric.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

universe u

open TensorProduct CategoryTheory Limits PointedCone AlgebraicGeometry

namespace ToricSanity

/-- The lattice vector `e = 1 ⊗ 1 ∈ N_ℝ = ℝ ⊗[ℤ] ℤ`. -/
noncomputable abbrev e : ℝ ⊗[ℤ] ℤ := (1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ)

/-- The ray `ℝ_{≥0} e` in `N_ℝ = ℝ ⊗[ℤ] ℤ`. -/
noncomputable abbrev ray : PointedCone ℝ (ℝ ⊗[ℤ] ℤ) := hull ℝ {e}

/-- The pairing of `m ∈ M = Hom(ℤ, ℤ)` with `e = 1 ⊗ 1` is `m(1)`. -/
theorem dualPairing_e (m : Module.Dual ℤ ℤ) : dualPairing m e = (m 1 : ℝ) := by
  simp [dualPairing, zsmul_eq_mul]

theorem e_ne_zero : e ≠ 0 := by
  intro h
  have := dualPairing_e LinearMap.id
  rw [h, map_zero] at this
  simp at this

theorem mem_ray_iff (v : ℝ ⊗[ℤ] ℤ) : v ∈ ray ↔ ∃ a : ℝ, 0 ≤ a ∧ a • e = v := by
  refine Submodule.mem_span_singleton.trans ⟨?_, ?_⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨a, ha, (Nonneg.mk_smul a ha e).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, Nonneg.mk_smul a ha e⟩

/-- The zero cone `{0}` is strongly convex polyhedral (spanned by no lattice points). -/
theorem bot_isStronglyConvexPolyhedral :
    (⊥ : PointedCone ℝ (ℝ ⊗[ℤ] ℤ)).IsStronglyConvexPolyhedral := by
  refine ⟨⟨∅, by simp⟩, ?_⟩
  ext x
  simp [mem_lineal]

/-- The ray `ℝ_{≥0} e` is strongly convex polyhedral. -/
theorem ray_isStronglyConvexPolyhedral : ray.IsStronglyConvexPolyhedral := by
  refine ⟨⟨{1}, by simp⟩, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [mem_lineal, mem_ray_iff, mem_ray_iff] at hx
  obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ := hx
  have h := congrArg (dualPairing LinearMap.id) hab
  simp only [map_smul, map_neg, dualPairing_e, LinearMap.id_apply, Int.cast_one, smul_eq_mul,
    mul_one] at h
  have ha0 : a = 0 := le_antisymm (neg_nonneg.1 (h ▸ hb)) ha
  subst ha0
  simp

/-- The whole line `N_ℝ`, spanned by `±e`, is not strongly convex: it contains a line. -/
theorem not_top_isStronglyConvexPolyhedral :
    ¬ (⊤ : PointedCone ℝ (ℝ ⊗[ℤ] ℤ)).IsStronglyConvexPolyhedral := by
  rintro ⟨-, h⟩
  have he : e ∈ (⊤ : PointedCone ℝ (ℝ ⊗[ℤ] ℤ)).lineal := by simp [mem_lineal]
  rw [h] at he
  exact e_ne_zero ((Submodule.mem_bot ℝ).1 he)

/-- The fan `{0}` consisting of the zero cone alone. -/
noncomputable def trivialFan : Fan ℤ where
  cones := {⊥}
  nonempty := Finset.singleton_nonempty _
  isStronglyConvexPolyhedral σ hσ := by
    rw [Finset.mem_singleton.1 hσ]
    exact bot_isStronglyConvexPolyhedral
  isFaceOf_mem σ hσ τ hτ := by
    rw [Finset.mem_singleton] at hσ ⊢
    subst hσ
    exact le_bot_iff.1 hτ.le
  inf_isFaceOf σ hσ τ hτ := by
    rw [Finset.mem_singleton] at hσ hτ
    subst hσ hτ
    rw [inf_idem]
    exact ⟨.rfl, .rfl⟩

/-- The zero cone alone is a fan. -/
theorem exists_fan_cones_eq_bot : ∃ F : Fan ℤ, F.cones = {⊥} := ⟨trivialFan, rfl⟩

/-- `{ray}` is not a fan: its face `{0}` is missing. -/
theorem not_exists_fan_cones_eq_ray : ¬ ∃ F : Fan ℤ, F.cones = {ray} := by
  rintro ⟨F, hF⟩
  have hmem : ray ∈ F.cones := by
    rw [hF]
    exact Finset.mem_singleton_self _
  have hface : (⊥ : PointedCone ℝ (ℝ ⊗[ℤ] ℤ)).IsFaceOf ray := by
    have hl : ((ray.lineal : Submodule ℝ (ℝ ⊗[ℤ] ℤ)) : PointedCone ℝ (ℝ ⊗[ℤ] ℤ)) = ⊥ := by
      rw [ray_isStronglyConvexPolyhedral.2]
      ext x
      exact Iff.rfl
    have h := IsFaceOf.lineal ray
    rw [hl] at h
    exact h
  have hbot := F.isFaceOf_mem ray hmem ⊥ hface
  rw [hF, Finset.mem_singleton] at hbot
  have he : e ∈ ray := Submodule.subset_span (Set.mem_singleton _)
  rw [← hbot] at he
  exact e_ne_zero ((Submodule.mem_bot _).1 he)

/-- The zero cone `{0}` lies in every fan: it is the lineality space of any cone of the fan, and a
face of it. -/
theorem bot_mem {N : Type u} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] (F : Fan N) :
    (⊥ : PointedCone ℝ (ℝ ⊗[ℤ] N)) ∈ F.cones := by
  obtain ⟨σ, hσ⟩ := F.nonempty
  have h := IsFaceOf.lineal σ
  rw [(F.isStronglyConvexPolyhedral σ hσ).2] at h
  exact F.isFaceOf_mem σ hσ ⊥ h

/-- In any fan, the intersection of two cones is again a cone of the fan. -/
theorem fan_inf_mem {N : Type u} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (F : Fan N) {σ τ : PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : σ ∈ F.cones) (hτ : τ ∈ F.cones) :
    σ ⊓ τ ∈ F.cones :=
  F.isFaceOf_mem σ hσ _ (F.inf_isFaceOf σ hσ τ hτ).1

/-- `{0}` is a face of the ray. -/
theorem bot_isFaceOf_ray : (⊥ : PointedCone ℝ (ℝ ⊗[ℤ] ℤ)).IsFaceOf ray := by
  refine ⟨bot_le, fun {x y a} hx hy ha hxy ↦ ?_⟩
  obtain ⟨b, hb, rfl⟩ := (mem_ray_iff x).1 hx
  obtain ⟨c, hc, rfl⟩ := (mem_ray_iff y).1 hy
  have h := congrArg (dualPairing LinearMap.id) ((Submodule.mem_bot _).1 hxy)
  simp only [map_add, map_smul, dualPairing_e, LinearMap.id_apply, Int.cast_one, smul_eq_mul,
    mul_one, map_zero] at h
  have hb0 : b = 0 := by nlinarith
  subst hb0
  simp

/-- The faces of the ray are `{0}` and the ray itself. -/
theorem eq_bot_or_eq_ray_of_isFaceOf {τ : PointedCone ℝ (ℝ ⊗[ℤ] ℤ)} (hτ : τ.IsFaceOf ray) :
    τ = ⊥ ∨ τ = ray := by
  by_cases he : e ∈ τ
  · exact Or.inr (le_antisymm hτ.le (Submodule.span_le.2 (Set.singleton_subset_iff.2 he)))
  · refine Or.inl (eq_bot_iff.2 fun v hv ↦ (Submodule.mem_bot _).2 ?_)
    obtain ⟨a, ha, rfl⟩ := (mem_ray_iff v).1 (hτ.le hv)
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · exact (he (hτ.mem_of_smul_add_mem (Submodule.subset_span (Set.mem_singleton _))
        (zero_mem _) ha (by simpa using hv))).elim

open Classical in
/-- The fan `{0, ℝ_{≥0} e}` in `N_ℝ = ℝ ⊗[ℤ] ℤ`: the ray and its face `{0}`, the fan of the affine
line `𝔸¹ = Spec k[ℕ]` (Scholze, *Perfectoid spaces*, §8, Definition 8.2 (ii), p. 45).
 -/
noncomputable def affineLineFan : Fan ℤ where
  cones := {⊥, ray}
  nonempty := Finset.insert_nonempty _ _
  isStronglyConvexPolyhedral σ hσ := by
    rcases Finset.mem_insert.1 hσ with rfl | hσ
    · exact bot_isStronglyConvexPolyhedral
    · rw [Finset.mem_singleton.1 hσ]
      exact ray_isStronglyConvexPolyhedral
  isFaceOf_mem σ hσ τ hτ := by
    rcases Finset.mem_insert.1 hσ with rfl | hσ
    · exact Finset.mem_insert.2 (Or.inl (le_bot_iff.1 hτ.le))
    · rw [Finset.mem_singleton.1 hσ] at hτ
      rcases eq_bot_or_eq_ray_of_isFaceOf hτ with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self _))
  inf_isFaceOf σ hσ τ hτ := by
    rcases Finset.mem_insert.1 hσ with rfl | hσ <;> rcases Finset.mem_insert.1 hτ with rfl | hτ
    · rw [inf_idem]
      exact ⟨.rfl, .rfl⟩
    · rw [Finset.mem_singleton.1 hτ, bot_inf_eq]
      exact ⟨.rfl, bot_isFaceOf_ray⟩
    · rw [Finset.mem_singleton.1 hσ, inf_bot_eq]
      exact ⟨bot_isFaceOf_ray, .rfl⟩
    · rw [Finset.mem_singleton.1 hσ, Finset.mem_singleton.1 hτ, inf_idem]
      exact ⟨.rfl, .rfl⟩

theorem mem_dualSemigroup_iff {N : Type u} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (σ : PointedCone ℝ (ℝ ⊗[ℤ] N)) (m : Module.Dual ℤ N) :
    m ∈ dualSemigroup σ ↔ ∀ v ∈ σ, 0 ≤ dualPairing m v :=
  Iff.rfl

/-- The dual semigroup of the ray `ℝ_{≥0} e` is `{m ∈ M | m(1) ≥ 0}`. -/
theorem mem_dualSemigroup_ray (m : Module.Dual ℤ ℤ) : m ∈ dualSemigroup ray ↔ 0 ≤ m 1 := by
  rw [mem_dualSemigroup_iff]
  constructor
  · intro h
    have := h e (Submodule.subset_span (Set.mem_singleton _))
    rw [dualPairing_e] at this
    exact_mod_cast this
  · intro h v hv
    obtain ⟨a, ha, rfl⟩ := (mem_ray_iff v).1 hv
    rw [map_smul, dualPairing_e, smul_eq_mul]
    exact mul_nonneg ha (by exact_mod_cast h)

/-- The dual semigroup of the zero cone is all of `M`, so `U_0 = Spec k[M]` is the torus. -/
theorem dualSemigroup_bot : dualSemigroup (⊥ : PointedCone ℝ (ℝ ⊗[ℤ] ℤ)) = ⊤ := by
  refine eq_top_iff.2 fun m _ v hv ↦ ?_
  rw [(Submodule.mem_bot _).1 hv, map_zero]

instance : Subsingleton {σ // σ ∈ trivialFan.cones} :=
  ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩

/-- The zero cone, as an object of the index category of `trivialFan`. -/
noncomputable def botCone : {σ // σ ∈ trivialFan.cones} := ⟨⊥, Finset.mem_singleton_self _⟩

/-- The zero cone is terminal in the index category of `trivialFan`. -/
noncomputable def isTerminalBotCone : IsTerminal botCone :=
  IsTerminal.ofUniqueHom (fun _ ↦ homOfLE (le_of_eq (Subsingleton.elim _ _)))
    (fun _ _ ↦ Subsingleton.elim _ _)

instance (k : Type) [Field k] : HasColimit (trivialFan.chartDiagram k) :=
  ⟨⟨_, colimitOfDiagramTerminal isTerminalBotCone _⟩⟩

/-- For the fan `{0}`, `X_Σ` is the chart `U_0 = Spec k[0^∨ ∩ M]`. -/
theorem toricVariety_trivialFan (k : Type) [Field k] :
    Nonempty (trivialFan.toricVariety k ≅
      Spec (CommRingCat.of (AddMonoidAlgebra k (dualSemigroup (⊥ : PointedCone ℝ (ℝ ⊗[ℤ] ℤ)))))) :=
  ⟨colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal isTerminalBotCone _⟩⟩

section ToricData

open MonoidalCategory

variable {N : Type u} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] (k : Type u)
  [Field k] (F : Fan N) [HasColimit (F.chartDiagram k)]

/-- On each chart `U_σ`, the structure morphism `X_Σ → Spec k` is `Spec (k → k[σ^∨ ∩ M])`. -/
theorem colimit_ι_toricVarietyOver_hom (σ : {σ // σ ∈ F.cones}) :
    colimit.ι (F.chartDiagram k) σ ≫ (F.toricVarietyOver k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (dualSemigroup σ.1)))) :=
  colimit.ι_desc _ _

omit [HasColimit (F.chartDiagram k)] in
open MonObj in
/-- The action of `T_N` on a chart `U_σ` is `(t, u) ↦ t · u`, through `T_N → U_σ` and the
multiplication of `U_σ`. -/
theorem chartSmul_smul (σ : {σ // σ ∈ F.cones}) : (F.chartSmul k σ).smul =
    F.torusHom k σ ▷ _ ≫ μ[(F.chartDiagramOver k).obj σ] := rfl

omit [HasColimit (F.chartDiagram k)] in
/-- The chart maps `U_τ → U_σ` are `T_N`-equivariant. -/
theorem chartSmul_naturality {τ σ : {σ // σ ∈ F.cones}} (f : τ ⟶ σ) :
    splitTorus k N ◁ (F.chartDiagramOver k).map f ≫ (F.chartSmul k σ).smul =
      (F.chartSmul k τ).smul ≫ (F.chartDiagramOver k).map f := by
  have hcomp : F.torusHom k τ ≫ (F.chartDiagramOver k).map f = F.torusHom k σ := by
    have : F.torusHomBialg k τ ≫ (F.chartMon k).map f = F.torusHomBialg k σ := by
      simp only [Fan.torusHomBialg, Fan.chartMon, Functor.comp_map, Fan.chartBialg,
        ← Functor.map_comp, ← op_comp, ← CommBialgCat.ofHom_comp,
        ← AddMonoidAlgebra.mapDomainBialgHom_comp]
      rfl
    exact congrArg Mon.Hom.hom this
  rw [chartSmul_smul, chartSmul_smul, ← hcomp, Category.assoc, IsMonHom.mul_hom,
    tensorHom_def, comp_whiskerRight, Category.assoc, whisker_exchange_assoc, Category.assoc,
    whisker_exchange_assoc]

/-- The action morphism of `torusAction` is `torusSmul`. -/
theorem torusAction_smul
    [∀ Y : Over (Spec (CommRingCat.of k)), PreservesColimit (F.chartDiagramOver k) (tensorLeft Y)] :
    ModObj.smul (M := splitTorus k N) (X := F.toricVarietyOver k) = F.torusSmul k := rfl

open MonObj in
/-- The base point of `X_Σ` is the unit `1` of the chart `U_{0}`. -/
theorem basepoint_eq_one :
    F.basepoint k = η[(F.chartDiagramOver k).obj F.botCone] ≫ F.chartι k F.botCone := by
  rw [Fan.basepoint, IsMonHom.one_hom_assoc]

open MonObj in
/-- The action of `T_N` on `X_Σ` extends the regular action on `U_{0}`: the orbit map `t ↦ t · x`
of the base point is `T_N → U_{0} ⊆ X_Σ`. -/
theorem orbitMap_basepoint
    [∀ Y : Over (Spec (CommRingCat.of k)), PreservesColimit (F.chartDiagramOver k) (tensorLeft Y)] :
    orbitMap (N := N) (F.basepoint k) = F.torusHom k F.botCone ≫ F.chartι k F.botCone := by
  simp only [orbitMap, Fan.basepoint, whiskerLeft_comp, Category.assoc]
  have hι : splitTorus k N ◁ F.chartι k F.botCone ≫ F.torusSmul k =
      (F.chartSmul k F.botCone).smul ≫ F.chartι k F.botCone :=
    (F.isColimitTensorLeft k _).fac _ F.botCone
  rw [torusAction_smul, hι, chartSmul_smul,
    Category.assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc, ← whiskerLeft_comp_assoc, IsMonHom.one_hom,
    MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

end ToricData

/-- The fan `{0}` has no rays, so its only T-Weil divisor is `0`. -/
theorem torusInvariantWeilDivisors_trivialFan (k : Type) [Field k] :
    trivialFan.torusInvariantWeilDivisors k = ⊥ := by
  refine eq_bot_iff.2 fun D hD ↦ (AddSubgroup.mem_bot).2 ?_
  apply Function.locallyFinsuppWithin.ext
  intro x
  by_contra hx
  obtain ⟨τ, hτ, -⟩ := hD x (by simpa using hx)
  rw [Finset.mem_singleton.1 τ.2] at hτ
  simp only [Submodule.bot_coe] at hτ
  have h0 := congrArg (fun S : Submodule ℝ (ℝ ⊗[ℤ] ℤ) ↦ Module.finrank ℝ S)
    (Submodule.span_singleton_eq_bot.2 (rfl : (0 : ℝ ⊗[ℤ] ℤ) = 0))
  simp only [finrank_bot] at h0
  rw [h0] at hτ
  exact zero_ne_one hτ

/-- The orbit closure `V(0)` of the zero cone is the whole of `X_Σ`. -/
theorem orbitClosure_trivialFan_bot (k : Type) [Field k] :
    trivialFan.orbitClosure k botCone = Set.univ := by
  have hs : {f : AddMonoidAlgebra k (dualSemigroup botCone.1) | ∃ m : dualSemigroup botCone.1,
      (∃ v ∈ botCone.1, 0 < dualPairing (m : Module.Dual ℤ ℤ) v) ∧
        f = AddMonoidAlgebra.single m 1} = ∅ := by
    ext f
    refine ⟨?_, fun h ↦ by simp at h⟩
    rintro ⟨m, ⟨v, hv, hpos⟩, -⟩
    rw [(Submodule.mem_bot _).1 hv, map_zero] at hpos
    exact lt_irrefl _ hpos
  have := isIso_ι_of_isTerminal isTerminalBotCone (trivialFan.chartDiagram k)
  have hsurj : Function.Surjective (colimit.ι (trivialFan.chartDiagram k) botCone).base :=
    (colimit.ι (trivialFan.chartDiagram k) botCone).surjective
  rw [Fan.orbitClosure, hs, PrimeSpectrum.zeroLocus_empty]
  refine Set.eq_univ_of_forall fun y ↦ subset_closure ?_
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨x, Set.mem_univ _, hx⟩

open Classical in
/-- `D(τ)` takes the value `1` at the point whose closure is `orbitClosure τ`, `0` elsewhere. -/
theorem torusInvariantDivisor_apply {N : Type u} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (k : Type u) [Field k] (F : Fan N) [HasColimit (F.chartDiagram k)]
    (τ : {σ // σ ∈ F.cones}) (x : F.toricVariety k) :
    F.torusInvariantDivisor k τ x = if closure {x} = F.orbitClosure k τ then 1 else 0 :=
  rfl

/-- The divisor `D(τ)` of a ray `τ` is a T-Weil divisor. -/
theorem torusInvariantDivisor_mem {N : Type u} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (k : Type u) [Field k] (F : Fan N) [HasColimit (F.chartDiagram k)]
    (τ : {σ // σ ∈ F.cones})
    (hτ : Module.finrank ℝ (Submodule.span ℝ (τ.1 : Set (ℝ ⊗[ℤ] N))) = 1) :
    F.torusInvariantDivisor k τ ∈ F.torusInvariantWeilDivisors k := by
  intro x hx
  refine ⟨τ, hτ, ?_⟩
  by_contra h
  exact hx (if_neg h)

/-- The ray, as an object of the index category of `affineLineFan`. -/
noncomputable abbrev rayCone : {σ // σ ∈ affineLineFan.cones} :=
  ⟨ray, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- The ray is terminal in the index category of `affineLineFan`. -/
noncomputable def isTerminalRayCone : IsTerminal rayCone :=
  IsTerminal.ofUniqueHom
    (fun σ ↦ homOfLE (by
      rcases Finset.mem_insert.1 σ.2 with h | h
      · change σ.1 ≤ ray
        rw [h]
        exact bot_le
      · exact (le_of_eq (Finset.mem_singleton.1 h) : σ.1 ≤ ray)))
    (fun _ _ ↦ Subsingleton.elim _ _)

instance (k : Type) [Field k] : HasColimit (affineLineFan.chartDiagram k) :=
  ⟨⟨_, colimitOfDiagramTerminal isTerminalRayCone _⟩⟩

/-- The ray spans a line: its `ℝ`-span has dimension one. -/
theorem finrank_span_ray : Module.finrank ℝ (Submodule.span ℝ (ray : Set (ℝ ⊗[ℤ] ℤ))) = 1 := by
  rw [Submodule.span_span_of_tower, finrank_span_singleton e_ne_zero]

/-- The character `m ↦ [m(1) = 0]` of `ray^∨ ∩ M ≅ ℕ`: evaluation of `k[ray^∨ ∩ M] = k[x]` at the
origin `x = 0`. -/
noncomputable def evalOrigin (k : Type) [Field k] :
    AddMonoidAlgebra k (dualSemigroup ray) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k _
    { toFun m := if (m.toAdd : Module.Dual ℤ ℤ) 1 = 0 then 1 else 0
      map_one' := by simp
      map_mul' a b := by
        have ha := (mem_dualSemigroup_ray _).1 a.toAdd.2
        have hb := (mem_dualSemigroup_ray _).1 b.toAdd.2
        simp only [toAdd_mul, AddSubmonoid.coe_add, LinearMap.add_apply]
        by_cases h₁ : (a.toAdd : Module.Dual ℤ ℤ) 1 = 0 <;>
          by_cases h₂ : (b.toAdd : Module.Dual ℤ ℤ) 1 = 0 <;> simp [h₁, h₂]; omega }

/-- The character `m ↦ 1`: evaluation of `k[ray^∨ ∩ M] = k[x]` at `x = 1`. -/
noncomputable def evalOne (k : Type) [Field k] :
    AddMonoidAlgebra k (dualSemigroup ray) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k _ 1

theorem evalOrigin_single (k : Type) [Field k] (m : dualSemigroup ray) (c : k) :
    evalOrigin k (AddMonoidAlgebra.single m c) =
      if (m : Module.Dual ℤ ℤ) 1 = 0 then c else 0 := by
  simp [evalOrigin, AddMonoidAlgebra.lift_single]

/-- The ideal of the origin of `U_ray = 𝔸¹` is spanned by the monomials `χ^m` with `m(1) > 0`. -/
theorem ker_evalOrigin (k : Type) [Field k] :
    RingHom.ker (evalOrigin k) = Ideal.span {f | ∃ m : dualSemigroup ray,
      (∃ v ∈ ray, 0 < dualPairing (m : Module.Dual ℤ ℤ) v) ∧
        f = AddMonoidAlgebra.single m 1} := by
  have hpos : ∀ m : dualSemigroup ray, (m : Module.Dual ℤ ℤ) 1 ≠ 0 →
      AddMonoidAlgebra.single m (1 : k) ∈ {f | ∃ m : dualSemigroup ray,
        (∃ v ∈ ray, 0 < dualPairing (m : Module.Dual ℤ ℤ) v) ∧
          f = AddMonoidAlgebra.single m 1} := by
    intro m hm
    refine ⟨m, ⟨e, Submodule.subset_span (Set.mem_singleton _), ?_⟩, rfl⟩
    rw [dualPairing_e]
    have := (mem_dualSemigroup_ray _).1 m.2
    exact_mod_cast lt_of_le_of_ne this (Ne.symm hm)
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.2 ?_)
  · have key : ∀ g : AddMonoidAlgebra k (dualSemigroup ray),
        g - AddMonoidAlgebra.single 0 (evalOrigin k g) ∈ Ideal.span {f | ∃ m : dualSemigroup
          ray, (∃ v ∈ ray, 0 < dualPairing (m : Module.Dual ℤ ℤ) v) ∧
            f = AddMonoidAlgebra.single m 1} := by
      intro g
      induction g using AddMonoidAlgebra.induction_linear with
      | zero =>
        rw [map_zero, AddMonoidAlgebra.single_zero, sub_zero]
        exact zero_mem _
      | add g₁ g₂ h₁ h₂ =>
        convert Ideal.add_mem _ h₁ h₂ using 1
        rw [map_add, AddMonoidAlgebra.single_add]
        abel
      | single m c =>
        rw [evalOrigin_single]
        by_cases hm : (m : Module.Dual ℤ ℤ) 1 = 0
        · have hm0 : m = 0 := Subtype.ext (LinearMap.ext_ring hm)
          simp [hm0]
        · rw [if_neg hm, AddMonoidAlgebra.single_zero, sub_zero]
          have h := Ideal.mul_mem_left _ (AddMonoidAlgebra.single 0 c)
            (Ideal.subset_span (hpos m hm))
          rwa [AddMonoidAlgebra.single_mul_single, zero_add, mul_one] at h
    simpa [(RingHom.mem_ker).1 hf] using key f
  · rintro f ⟨m, ⟨v, hv, hmv⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, evalOrigin_single, if_neg]
    intro hm
    obtain ⟨a, -, rfl⟩ := (mem_ray_iff v).1 hv
    rw [map_smul, dualPairing_e, hm] at hmv
    simp at hmv

/-- The origin of `U_ray = 𝔸¹`, the point `x = 0`. -/
noncomputable def origin (k : Type) [Field k] :
    PrimeSpectrum (AddMonoidAlgebra k (dualSemigroup ray)) :=
  ⟨RingHom.ker (evalOrigin k), RingHom.ker_isPrime _⟩

/-- The point `x = 1` of `U_ray = 𝔸¹`. -/
noncomputable def unitPoint (k : Type) [Field k] :
    PrimeSpectrum (AddMonoidAlgebra k (dualSemigroup ray)) :=
  ⟨RingHom.ker (evalOne k), RingHom.ker_isPrime _⟩

/-- The origin of `X_Σ = 𝔸¹`, the image of the origin of the chart `U_ray`. -/
noncomputable def originX (k : Type) [Field k] : affineLineFan.toricVariety k :=
  (colimit.ι (affineLineFan.chartDiagram k) rayCone).base (origin k)

/-- The point `1` of `X_Σ = 𝔸¹`, the image of the point `1` of the chart `U_ray`. -/
noncomputable def unitPointX (k : Type) [Field k] : affineLineFan.toricVariety k :=
  (colimit.ι (affineLineFan.chartDiagram k) rayCone).base (unitPoint k)

/-- For the fan of `𝔸¹`, `D(ray)` is the closure of the origin. -/
theorem orbitClosure_affineLineFan_ray (k : Type) [Field k] :
    affineLineFan.orbitClosure k rayCone = closure {originX k} := by
  rw [Fan.orbitClosure, ← PrimeSpectrum.zeroLocus_span, ← ker_evalOrigin]
  change closure (_ '' PrimeSpectrum.zeroLocus
    ((origin k).asIdeal : Set (AddMonoidAlgebra k (dualSemigroup ray)))) = _
  rw [← PrimeSpectrum.closure_singleton]
  have := closure_image_closure (f := (colimit.ι (affineLineFan.chartDiagram k) rayCone).base)
    (s := {origin k}) (Scheme.Hom.continuous _)
  exact this.trans (congrArg closure Set.image_singleton)

/-- For the fan of `𝔸¹`, the orbit closure `D(ray)` (the origin) is neither empty nor all of
`X_Σ = 𝔸¹`. -/
theorem orbitClosure_affineLineFan_ray_nonempty_ne_univ (k : Type) [Field k] :
    (affineLineFan.orbitClosure k rayCone).Nonempty ∧
      affineLineFan.orbitClosure k rayCone ≠ Set.univ := by
  rw [orbitClosure_affineLineFan_ray]
  refine ⟨⟨_, subset_closure rfl⟩, fun h ↦ ?_⟩
  have := isIso_ι_of_isTerminal isTerminalRayCone (affineLineFan.chartDiagram k)
  have hy : originX k ⤳ unitPointX k := specializes_iff_mem_closure.2 (h ▸ Set.mem_univ _)
  have hle : origin k ≤ unitPoint k := (PrimeSpectrum.le_iff_specializes _ _).2
    (((colimit.ι (affineLineFan.chartDiagram k) rayCone).isOpenEmbedding.isInducing.specializes_iff
      (x := origin k) (y := unitPoint k)).1 hy)
  have hm : (LinearMap.id : Module.Dual ℤ ℤ) ∈ dualSemigroup ray :=
    (mem_dualSemigroup_ray _).2 zero_le_one
  have h0 : AddMonoidAlgebra.single ⟨LinearMap.id, hm⟩ (1 : k) ∈ (origin k).asIdeal := by
    simp [origin, RingHom.mem_ker, evalOrigin_single]
  have h1 := hle h0
  simp [unitPoint, RingHom.mem_ker, evalOne, AddMonoidAlgebra.lift_single] at h1

/-- For the fan of `𝔸¹`, the T-Weil divisors are not `0`: `D(ray)` is a nonzero cycle. -/
theorem torusInvariantWeilDivisors_affineLineFan_ne_bot (k : Type) [Field k] :
    affineLineFan.torusInvariantWeilDivisors k ≠ ⊥ := by
  intro h
  have hmem := torusInvariantDivisor_mem k affineLineFan rayCone finrank_span_ray
  rw [h, AddSubgroup.mem_bot] at hmem
  have hx := congrArg (fun D : AlgebraicCycle (affineLineFan.toricVariety k) ℤ ↦ D (originX k))
    hmem
  rw [torusInvariantDivisor_apply, if_pos (orbitClosure_affineLineFan_ray k).symm] at hx
  exact one_ne_zero hx

section Toric

variable (k : Type u) [Field k] (N : Type u) [AddCommGroup N] [Module.Free ℤ N]
  [Module.Finite ℤ N]

attribute [local instance] ToricVariety.action

/-- The stabiliser of the base point is trivial: the orbit map `T_N → X` is a monomorphism. -/
theorem toricVariety_mono_orbitMap (X : ToricVariety k N) :
    Mono (orbitMap (N := N) X.basepoint) := by
  have := X.isOpenImmersion_orbitMap
  exact Over.mono_of_mono_left _

/-- Non-instance: for `N = ℤ` no toric variety has a subsingleton underlying space. The orbit map
is injective and `T_ℤ = Spec k[M]` has two points (`(0)` and the ideal of `1`), so the point
`Spec k` with the trivial action is not a toric variety. -/
theorem not_subsingleton_toricVariety (k : Type) [Field k] (X : ToricVariety k ℤ) :
    ¬ Subsingleton X.X.left := by
  intro hX
  have := X.isOpenImmersion_orbitMap
  have hinj := (orbitMap (N := ℤ) X.basepoint).left.isOpenEmbedding.injective
  let ev : Module.Dual ℤ ℤ →+ ℤ :=
    { toFun m := m 1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let ρ := AddMonoidAlgebra.mapDomainRingHom k ev
  let p : PrimeSpectrum (AddMonoidAlgebra k (Module.Dual ℤ ℤ)) :=
    ⟨RingHom.ker ρ, RingHom.ker_isPrime _⟩
  let ψ : AddMonoidAlgebra k (Module.Dual ℤ ℤ) →ₐ[k] k := AddMonoidAlgebra.lift k k _ 1
  let q : PrimeSpectrum (AddMonoidAlgebra k (Module.Dual ℤ ℤ)) :=
    ⟨RingHom.ker ψ, RingHom.ker_isPrime _⟩
  have hpq : p ≠ q := by
    intro h
    have hmem : AddMonoidAlgebra.single LinearMap.id (1 : k) - 1 ∈ q.asIdeal := by
      simp [q, RingHom.mem_ker, ψ, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.one_def]
    rw [← h] at hmem
    have := congrArg (fun f : AddMonoidAlgebra k ℤ ↦ f.coeff 1) ((RingHom.mem_ker).1 hmem)
    simp [ρ, ev, AddMonoidAlgebra.one_def, Finsupp.mapDomain_sub, Finsupp.mapDomain_single] at this
  exact hpq (hinj (Subsingleton.elim (α := X.X.left) _ _))

/-- A toric variety is nonempty: it has the `k`-point `x`. -/
theorem toricVariety_nonempty (X : ToricVariety k N) : Nonempty X.X.left := by
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum k) := inferInstance
  exact ⟨X.basepoint.left.base p⟩

end Toric

section AffineLine

open MonoidalCategory

/-- The generator `m ↦ m(1)` (the identity of `ℤ`) of the semigroup `ray^∨ ∩ M ≅ ℕ`. -/
noncomputable def rayGen : dualSemigroup ray :=
  ⟨LinearMap.id, (mem_dualSemigroup_ray _).2 zero_le_one⟩

theorem rayGen_nsmul_apply (n : ℕ) :
    ((n • rayGen : dualSemigroup ray) : Module.Dual ℤ ℤ) 1 = n := by
  simp [rayGen]

/-- `ray^∨ ∩ M ≅ ℕ`, `m ↦ m(1)`. -/
noncomputable def dualSemigroupRayEquiv : dualSemigroup ray ≃+ ℕ where
  toFun m := ((m : Module.Dual ℤ ℤ) 1).toNat
  invFun n := n • rayGen
  left_inv m := by
    have h := (mem_dualSemigroup_ray _).1 m.2
    refine Subtype.ext (LinearMap.ext_ring ?_)
    rw [rayGen_nsmul_apply, Int.toNat_of_nonneg h]
  right_inv n := by simp only [rayGen_nsmul_apply, Int.toNat_natCast]
  map_add' a b :=
    Int.toNat_add ((mem_dualSemigroup_ray _).1 a.2) ((mem_dualSemigroup_ray _).1 b.2)

variable (k : Type) [Field k]

/-- `k[ray^∨ ∩ M] ≅ k[x]`: the chart `U_ray` is the affine line. -/
noncomputable def rayChartRingEquiv :
    AddMonoidAlgebra k (dualSemigroup ray) ≃+* Polynomial k :=
  (AddMonoidAlgebra.mapDomainRingEquiv k dualSemigroupRayEquiv).trans
    (Polynomial.toFinsuppIso k).symm

instance : IsDomain (AddMonoidAlgebra k (dualSemigroup ray)) :=
  (rayChartRingEquiv k).toMulEquiv.isDomain _

instance : IsIntegrallyClosed (AddMonoidAlgebra k (dualSemigroup ray)) :=
  IsIntegrallyClosed.of_equiv (rayChartRingEquiv k).symm

instance : AddMonoid.FG (dualSemigroup ray) :=
  AddMonoid.fg_of_surjective dualSemigroupRayEquiv.symm.toAddMonoidHom
    dualSemigroupRayEquiv.symm.surjective

/-- `k[M] = k[x, x⁻¹]` is the localisation of `k[ray^∨ ∩ M] = k[x]` at `x = χ^{rayGen}`. -/
theorem isLocalization_rayChart :
    letI := (AddMonoidAlgebra.mapDomainRingHom k (dualSemigroup ray).subtype).toAlgebra
    IsLocalization.Away (AddMonoidAlgebra.single rayGen (1 : k))
      (AddMonoidAlgebra k (Module.Dual ℤ ℤ)) := by
  let := (AddMonoidAlgebra.mapDomainRingHom k (dualSemigroup ray).subtype).toAlgebra
  have hφ (m : dualSemigroup ray) (c : k) : algebraMap (AddMonoidAlgebra k (dualSemigroup ray))
      (AddMonoidAlgebra k (Module.Dual ℤ ℤ)) (AddMonoidAlgebra.single m c) =
        AddMonoidAlgebra.single (m : Module.Dual ℤ ℤ) c := by
    simp [RingHom.algebraMap_toAlgebra, AddMonoidAlgebra.mapDomainRingHom_apply]
  have hunit : IsUnit (AddMonoidAlgebra.single (LinearMap.id : Module.Dual ℤ ℤ) (1 : k)) :=
    IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-LinearMap.id) 1) (by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def])
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    rw [map_pow, hφ]
    exact hunit.pow n
  · intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨(0, 1), by simp⟩
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨⟨x₁, s₁⟩, hx₁⟩ := h₁
      obtain ⟨⟨x₂, s₂⟩, hx₂⟩ := h₂
      refine ⟨(x₁ * s₂ + x₂ * s₁, s₁ * s₂), ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at hx₁ hx₂ ⊢
      rw [← hx₁, ← hx₂]
      ring
    | single m c =>
      set n := (-(m 1)).toNat
      have hmem : m + (n • rayGen : dualSemigroup ray) ∈ dualSemigroup ray := by
        rw [mem_dualSemigroup_ray, LinearMap.add_apply, rayGen_nsmul_apply]
        have := Int.self_le_toNat (-(m 1))
        omega
      refine ⟨(AddMonoidAlgebra.single ⟨_, hmem⟩ c,
        ⟨AddMonoidAlgebra.single rayGen 1 ^ n, n, rfl⟩), ?_⟩
      rw [map_pow, hφ, hφ, AddMonoidAlgebra.single_pow, one_pow,
        AddMonoidAlgebra.single_mul_single, mul_one]
      rfl
  · intro x y h
    refine ⟨1, ?_⟩
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact AddMonoidAlgebra.mapDomain_injective Subtype.val_injective h

/-- Every stalk of `𝔸¹ = U_ray` is an integrally closed domain (a localisation of `k[x]`). -/
theorem isNormal_rayChart (x : ((affineLineFan.chartDiagramOver k).obj rayCone).left) :
    IsDomain (((affineLineFan.chartDiagramOver k).obj rayCone).left.presheaf.stalk x) ∧
      IsIntegrallyClosed
        (((affineLineFan.chartDiagramOver k).obj rayCone).left.presheaf.stalk x) := by
  let R := CommRingCat.of (AddMonoidAlgebra k (dualSemigroup ray))
  let p : PrimeSpectrum R := x
  let S := (Spec R).presheaf.stalk p
  let _ : Algebra R S := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  have hle := p.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors S hle,
    isIntegrallyClosed_of_isLocalization S _ hle⟩

/-- Test of the toric variety (`n = 1`): the affine line `𝔸¹ = U_ray = Spec k[ray^∨ ∩ M]`, with
the standard action of `𝔾_m = T_ℤ` (through `T_ℤ → U_ray` and the multiplication of `U_ray`) and
base point `1`, satisfies every field of `ToricVariety`: it is separated, of finite type, normal,
and the orbit map `𝔾_m → 𝔸¹` (the spectrum of `k[x] → k[x, x⁻¹]`) is an open immersion with dense
range.
 -/
theorem test_affineLine :
    letI := affineLineFan.chartSmul k rayCone
    let X := (affineLineFan.chartDiagramOver k).obj rayCone
    let x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X :=
      MonObj.one ≫ affineLineFan.torusHom k rayCone
    IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧
      (∀ p : X.left, IsDomain (X.left.presheaf.stalk p) ∧
        IsIntegrallyClosed (X.left.presheaf.stalk p)) ∧
      IsOpenImmersion (orbitMap (N := ℤ) x).left ∧
      Dense (Set.range (orbitMap (N := ℤ) x).left.base) := by
  let := affineLineFan.chartSmul k rayCone
  intro X x
  have horbit : orbitMap (N := ℤ) x = affineLineFan.torusHom k rayCone := by
    change (ρ_ _).inv ≫ _ ◁ (MonObj.one ≫ affineLineFan.torusHom k rayCone) ≫
      affineLineFan.torusHom k rayCone ▷ _ ≫ MonObj.mul = _
    rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc, ← tensorHom_def_assoc,
      ← IsMonHom.mul_hom, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  have hoi : IsOpenImmersion (affineLineFan.torusHom k rayCone).left := by
    have h : (affineLineFan.torusHom k rayCone).left = Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (dualSemigroup ray).subtype)) := rfl
    let := (AddMonoidAlgebra.mapDomainRingHom k (dualSemigroup ray).subtype).toAlgebra
    have := isLocalization_rayChart k
    have := IsOpenImmersion.of_isLocalization (AddMonoidAlgebra.single rayGen (1 : k))
      (S := AddMonoidAlgebra k (Module.Dual ℤ ℤ))
    rw [RingHom.algebraMap_toAlgebra] at this
    rw [h]
    exact this
  refine ⟨?_, ?_, ?_, isNormal_rayChart k, ?_, ?_⟩
  · show IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k _)))
    infer_instance
  · show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k _)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap]
    exact AddMonoidAlgebra.finiteType_of_fg k _
  · show QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k _)))
    infer_instance
  · rw [horbit]
    exact hoi
  · rw [horbit]
    have : IrreducibleSpace (PrimeSpectrum (AddMonoidAlgebra k (dualSemigroup ray))) :=
      inferInstance
    have : Nonempty (splitTorus k ℤ).left :=
      inferInstanceAs (Nonempty (PrimeSpectrum (AddMonoidAlgebra k (Module.Dual ℤ ℤ))))
    exact IsOpen.dense (X := PrimeSpectrum (AddMonoidAlgebra k (dualSemigroup ray)))
      (affineLineFan.torusHom k rayCone).left.isOpenEmbedding.isOpen_range
      (Set.range_nonempty _)

/-- The affine line `𝔸¹ = U_ray` over a field `k`, with the standard action of `𝔾_m = T_ℤ` and base
point `1`, as a toric variety with cocharacter lattice `N = ℤ`: the toric variety `X_Σ` of the fan
`Σ = {0, ℝ_{≥0}}` (Scholze, *Perfectoid spaces*, §8, Definition 8.1, p. 44).
 -/
noncomputable def affineLineToricVariety : ToricVariety k ℤ where
  X := (affineLineFan.chartDiagramOver k).obj rayCone
  action := affineLineFan.chartSmul k rayCone
  isSeparated := (test_affineLine k).1
  locallyOfFiniteType := (test_affineLine k).2.1
  quasiCompact := (test_affineLine k).2.2.1
  isNormal := (test_affineLine k).2.2.2.1
  basepoint := MonObj.one ≫ affineLineFan.torusHom k rayCone
  isOpenImmersion_orbitMap := (test_affineLine k).2.2.2.2.1
  dense_range_orbitMap := (test_affineLine k).2.2.2.2.2

end AffineLine

end ToricSanity
