/-
The index of a linear map that carries a part of a space of functions into another one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingExistence
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex

/-!
# The index of an operator on a part of a space

A differential operator is linear on a space of admitted functions, and it carries a part of them
to admitted values.  It has a framing if its kernel and its cokernel have finite dimension, and the
index of the framing is the index of this linear map.  If the space of functions becomes larger and
the operator on the quotient is onto with a kernel of dimension one, the index grows by one.

## Main definition

* `FarFloer.Taubes.HasIndexOn W D k`: the operator `D` has the index `k` on the space `W`.

## Main results

* `FarFloer.Taubes.exists_isFraming_iff`: framings and the index.
* `FarFloer.Taubes.hasIndexOn_iff_of_le`, `FarFloer.Taubes.hasIndexOn_add_one`: the index on a
  larger space.
* `FarFloer.Taubes.hasIndexOn_congr`: the index of a conjugate operator.
-/

open FarTopology.InstantonClosed.Cylinder Module SingularInstanton

noncomputable section

namespace FarFloer.Taubes

section Index

variable {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C]

/-- The linear map `f` has kernel and cokernel of finite dimension and the index `k`. -/
def HasLinearIndex (f : A →ₗ[ℝ] B) (k : ℤ) : Prop :=
  FiniteDimensional ℝ f.ker ∧ FiniteDimensional ℝ (B ⧸ f.range) ∧ f.index = k

/-- The index of a composition. -/
theorem hasLinearIndex_comp {i : A →ₗ[ℝ] B} {l : ℤ} (hi : HasLinearIndex i l) (f : B →ₗ[ℝ] C)
    {k : ℤ} : HasLinearIndex (f ∘ₗ i) (k + l) ↔ HasLinearIndex f k := by
  have := hi.1
  have := hi.2.1
  have h1 (h2 : FiniteDimensional ℝ f.ker) (h3 : FiniteDimensional ℝ (C ⧸ f.range)) :
      (f ∘ₗ i).index = k + l ↔ f.index = k := by
    rw [LinearMap.index_comp, hi.2.2, add_left_inj]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.1
    have := h.2.1
    have h2 : FiniteDimensional ℝ (i.range.comap f.ker.subtype) :=
      Module.Finite.of_surjective (i.restrict (p := (f ∘ₗ i).ker) (q := f.ker) (fun _ h => h)
        |>.codRestrict _ fun x => ⟨x, rfl⟩) fun ⟨⟨_, hy⟩, x, hx⟩ =>
          ⟨⟨x, (congrArg f hx).trans hy⟩, Subtype.ext (Subtype.ext hx)⟩
    have h3 : FiniteDimensional ℝ (f.ker ⧸ i.range.comap f.ker.subtype) :=
      FiniteDimensional.of_injective (Submodule.mapQ _ i.range f.ker.subtype le_rfl) <|
        LinearMap.ker_eq_bot.1 (by rw [Submodule.ker_mapQ, Submodule.mkQ_map_self])
    have h4 := Module.Finite.of_submodule_quotient (i.range.comap f.ker.subtype)
    have h5 : FiniteDimensional ℝ (C ⧸ f.range) := Module.Finite.of_surjective _
      (Submodule.factor_surjective (LinearMap.range_comp_le_range i f))
    exact ⟨h4, h5, (h1 h4 h5).1 h.2.2⟩
  · have := h.1
    have := h.2.1
    exact ⟨by rw [LinearMap.ker_comp]; infer_instance, by rw [LinearMap.range_comp]; infer_instance,
      (h1 h.1 h.2.1).2 h.2.2⟩

theorem hasLinearIndex_equiv (e : A ≃ₗ[ℝ] B) : HasLinearIndex e.toLinearMap 0 := by
  refine ⟨?_, ?_, e.index_eq_zero⟩
  · rw [LinearEquiv.ker]
    infer_instance
  · rw [LinearEquiv.range]
    infer_instance

theorem hasLinearIndex_comp_equiv (e : A ≃ₗ[ℝ] B) (f : B →ₗ[ℝ] C) {k : ℤ} :
    HasLinearIndex (f ∘ₗ e.toLinearMap) k ↔ HasLinearIndex f k := by
  simpa using hasLinearIndex_comp (hasLinearIndex_equiv e) f (k := k)

theorem hasLinearIndex_equiv_comp (f : A →ₗ[ℝ] B) (e : B ≃ₗ[ℝ] C) {k : ℤ} :
    HasLinearIndex (e.toLinearMap ∘ₗ f) k ↔ HasLinearIndex f k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (hasLinearIndex_comp h e.symm.toLinearMap (k := 0)).2 (hasLinearIndex_equiv e.symm)
    rwa [zero_add, ← LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.id_comp] at h1
  · simpa using (hasLinearIndex_comp h e.toLinearMap (k := 0)).2 (hasLinearIndex_equiv e)

end Index

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {W W' : Submodule ℝ U} {Q0 : Set (U → ℝ)}
  {D D' : U → U} {k : ℤ}

variable (W D k) in
/-- The operator `D` is linear on the space `W`, and it has the index `k` on the part of the space
that it carries to the space. -/
def HasIndexOn : Prop :=
  ∃ hD : IsLinearMap ℝ fun u : W => D u, HasLinearIndex ((hD.mk' _).submoduleComap W) k

/-- **Framings and the index.** -/
theorem exists_isFraming_iff (hD : IsLinearMap ℝ fun u : W => D u)
    (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : W => q u)
    (hsep : ∀ u ∈ W, (∀ q ∈ Q0, q u = 0) → u = 0) :
    (∃ b : Border U U, b.IsFraming D W W Q0 ∧ (b.n : ℤ) - b.m = k) ↔ HasIndexOn W D k := by
  rw [HasIndexOn, exists_prop_of_true hD]
  let U1 : Submodule ℝ U := (W.comap (hD.mk' _)).map W.subtype
  have hU1 {u : U} : u ∈ U1 ↔ u ∈ W ∧ D u ∈ W := by simp [U1, and_comm]
  have hle {u : U} (hu : u ∈ U1) : u ∈ W := (hU1.1 hu).1
  have hD1 : IsLinearMap ℝ fun u : U1 => D u :=
    ⟨fun u v => hD.map_add ⟨u, hle u.2⟩ ⟨v, hle v.2⟩, fun c u => hD.map_smul c ⟨u, hle u.2⟩⟩
  have hQ1 (q : U → ℝ) (hq : q ∈ Q0) : IsLinearMap ℝ fun u : U1 => q u :=
    ⟨fun u v => (hQ q hq).map_add ⟨u, hle u.2⟩ ⟨v, hle v.2⟩,
      fun c u => (hQ q hq).map_smul c ⟨u, hle u.2⟩⟩
  have hmaps (u : U) (hu : u ∈ U1) : D u ∈ W := (hU1.1 hu).2
  have hb (b : Border U U) : b.IsFraming D W W Q0 ↔ b.IsFraming D U1 W Q0 := by
    refine and_congr_right fun hψ => and_congr_right fun hq => ?_
    have h1 (x : U × (Fin b.m → ℝ)) (f : U) (hf : f ∈ W) (y : Fin b.n → ℝ) :
        x.1 ∈ W ∧ Border.extend D b.ψ b.Q b.M x = (f, y) ↔
          x.1 ∈ U1 ∧ Border.extend D b.ψ b.Q b.M x = (f, y) :=
      and_congr_left fun h => ⟨fun hx => hU1.2 ⟨hx, ?_⟩, hle⟩
    · refine ⟨fun ⟨h2, h3, h4⟩ => ⟨fun u hu v hv => h2 u (hle hu) v (hle hv), fun c u hu =>
        h3 c u (hle hu), fun f hf y => ?_⟩, fun ⟨_, _, h4⟩ => ⟨fun u hu v hv => ?_,
          fun c u hu => ?_, fun f hf y => ?_⟩⟩
      · simpa only [SetLike.mem_coe, ← h1 _ f hf y] using h4 f hf y
      · exact funext fun i => (hQ _ (hq i)).map_add ⟨u, hu⟩ ⟨v, hv⟩
      · exact funext fun i => (hQ _ (hq i)).map_smul c ⟨u, hu⟩
      · simpa only [SetLike.mem_coe, h1 _ f hf y] using h4 f hf y
    · rw [eq_sub_of_add_eq (congrArg Prod.fst h)]
      exact W.sub_mem hf (W.sum_mem fun j _ => W.smul_mem _ (hψ j))
  have h1 : (hD.mk' _).submoduleComap W =
      restrictMap hD1 hmaps ∘ₗ (W.equivSubtypeMap (W.comap (hD.mk' _))).toLinearMap := rfl
  rw [h1, hasLinearIndex_comp_equiv]
  simp only [hb]
  refine ⟨fun ⟨b, h, hk⟩ => ?_, fun h => ?_⟩
  · obtain ⟨h2, h3, h4⟩ := index_eq_of_isFraming hD1 hmaps h
    exact ⟨h2, h3, h4.trans hk⟩
  · have := h.1
    have := h.2.1
    have h2 : ∃ V : Submodule ℝ U, FiniteDimensional ℝ V ∧ V ≤ W ∧
        ∀ f ∈ W, ∃ u ∈ U1, f - D u ∈ V := by
      obtain ⟨V, hV⟩ := (restrictMap hD1 hmaps).range.exists_isCompl
      have := ((restrictMap hD1 hmaps).range.quotientEquivOfIsCompl V hV).finiteDimensional
      refine ⟨V.map W.subtype, inferInstance, W.map_subtype_le V, fun f hf => ?_⟩
      obtain ⟨_, ⟨u, rfl⟩, v, hv, h3⟩ := Submodule.mem_sup.1
        (hV.sup_eq_top ▸ Submodule.mem_top (x := (⟨f, hf⟩ : W)))
      exact ⟨u, u.2, v, hv, eq_sub_of_add_eq' (congrArg Subtype.val h3)⟩
    obtain ⟨b, hb⟩ := exists_isFraming hD1 hmaps
      ⟨(restrictMap hD1 hmaps).ker.map U1.subtype, inferInstance, fun u hu h0 =>
        ⟨⟨u, hu⟩, Subtype.ext h0, rfl⟩⟩ h2 hQ1 fun u hu => hsep u (hle hu)
    exact ⟨b, hb, (index_eq_of_isFraming hD1 hmaps hb).2.2.symm.trans h.2.2⟩

/-- If every value on the larger space is one on the smaller space up to an image, an operator has
the same index over both spaces. -/
theorem hasLinearIndex_submoduleComap_iff (hle : W ≤ W') {F : W' →ₗ[ℝ] U}
    (hon : ∀ g ∈ W', ∃ u : W', F u ∈ W' ∧ g - F u ∈ W) :
    HasLinearIndex (F.submoduleComap W') k ↔ HasLinearIndex (F.submoduleComap W) k := by
  let e (Z : Submodule ℝ U) : (F.submoduleComap Z).ker ≃ₗ[ℝ] F.ker :=
    { toFun := fun x => ⟨x.1, congrArg Subtype.val x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.1, by rw [Submodule.mem_comap, x.2]; exact Z.zero_mem⟩,
        Subtype.ext x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : (W ⧸ (F.submoduleComap W).range) →ₗ[ℝ] W' ⧸ (F.submoduleComap W').range :=
    Submodule.mapQ _ _ (Submodule.inclusion hle) <| by
      rintro _ ⟨u, rfl⟩
      exact ⟨⟨u.1, hle u.2⟩, rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 fun q hq => ?_, fun q => ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
      have h3 : F u.1 = x := congrArg Subtype.val hu
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨u.1, by
        rw [Submodule.mem_comap, h3]; exact x.2⟩, Subtype.ext h3⟩
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨u, hu', h3⟩ := hon x x.2
      have h4 : (⟨_, hle h3⟩ : W') - x ∈ (F.submoduleComap W').range :=
        ⟨-⟨u, hu'⟩, Subtype.ext ((F.map_neg _).trans (sub_sub_cancel_left _ _).symm)⟩
      exact ⟨Submodule.mkQ _ ⟨_, h3⟩, (Submodule.Quotient.eq _).2 h4⟩
  have h3 := LinearEquiv.ofBijective g hg
  have h4 := (e W').trans (e W).symm
  rw [HasLinearIndex, HasLinearIndex, LinearMap.index_eq_finrank_sub,
    LinearMap.index_eq_finrank_sub, h3.finrank_eq, h4.finrank_eq]
  exact and_congr ⟨fun _ => .equiv h4, fun _ => .equiv h4.symm⟩
    (and_congr_left' ⟨fun _ => .equiv h3.symm, fun _ => .equiv h3⟩)

/-- **The same index on a larger space.**  Let the operator on the quotient of two spaces be
bijective.  Then the indices on the spaces agree. -/
theorem hasIndexOn_iff_of_le (hle : W ≤ W') (hD' : IsLinearMap ℝ fun u : W' => D u)
    (hon : ∀ g ∈ W', ∃ u ∈ W', D u ∈ W' ∧ g - D u ∈ W) (hker : ∀ u ∈ W', D u ∈ W → u ∈ W) :
    HasIndexOn W' D k ↔ HasIndexOn W D k := by
  have hD : IsLinearMap ℝ fun u : W => D u :=
    ⟨fun u v => hD'.map_add ⟨u, hle u.2⟩ ⟨v, hle v.2⟩, fun c u => hD'.map_smul c ⟨u, hle u.2⟩⟩
  rw [HasIndexOn, exists_prop_of_true hD', HasIndexOn, exists_prop_of_true hD,
    hasLinearIndex_submoduleComap_iff hle fun g hg =>
      (hon g hg).elim fun u h => ⟨⟨u, h.1⟩, h.2⟩]
  let e : W.comap (hD.mk' _) ≃ₗ[ℝ] W.comap (hD'.mk' _) :=
    { toFun := fun x => ⟨⟨x.1, hle x.1.2⟩, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.1, hker x.1 x.1.2 x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (hasLinearIndex_comp_equiv e _).symm

/-- **The index on a larger space.**  Let the operator on the quotient of two spaces be onto with a
kernel of dimension one.  Then the index on the larger space is greater by one. -/
theorem hasIndexOn_add_one (hle : W ≤ W') (hD' : IsLinearMap ℝ fun u : W' => D u)
    (hon : ∀ g ∈ W', ∃ u ∈ W', D u ∈ W' ∧ g - D u ∈ W) {w : U} (hw : w ∈ W') (hwW : w ∉ W)
    (hDw : D w ∈ W) (hker : ∀ u ∈ W', D u ∈ W → ∃ c : ℝ, u - c • w ∈ W) :
    HasIndexOn W' D (k + 1) ↔ HasIndexOn W D k := by
  have hD : IsLinearMap ℝ fun u : W => D u :=
    ⟨fun u v => hD'.map_add ⟨u, hle u.2⟩ ⟨v, hle v.2⟩, fun c u => hD'.map_smul c ⟨u, hle u.2⟩⟩
  rw [HasIndexOn, exists_prop_of_true hD', HasIndexOn, exists_prop_of_true hD,
    hasLinearIndex_submoduleComap_iff hle fun g hg =>
      (hon g hg).elim fun u h => ⟨⟨u, h.1⟩, h.2⟩]
  let F : W' →ₗ[ℝ] U := hD'.mk' _
  let i : W.comap (hD.mk' _) →ₗ[ℝ] W.comap F :=
    (Submodule.inclusion hle).restrict fun _ h => h
  have hi : Function.Injective i := fun x y h => by
    have h1 := congrArg (fun z : W.comap F => ((z : W') : U)) h
    exact Subtype.ext (Subtype.ext h1)
  -- the functions that the operator carries to the smaller space
  have h1 : HasLinearIndex i (-1) := by
    let w' : W.comap F := ⟨⟨w, hw⟩, hDw⟩
    have h2 : finrank ℝ (W.comap F ⧸ i.range) = 1 := by
      refine finrank_eq_one (i.range.mkQ w') (fun h => ?_) fun q => ?_
      · obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
        have h3 : (x : U) = w := congrArg (fun z : W.comap F => ((z : W') : U)) hx
        exact hwW (h3 ▸ x.1.2)
      · obtain ⟨u, rfl⟩ := i.range.mkQ_surjective q
        obtain ⟨c, hc⟩ := hker u.1 u.1.2 u.2
        have h3 : (hD.mk' _) ⟨_, hc⟩ ∈ W := (u - c • w').2
        have h4 : u - c • w' ∈ i.range := ⟨⟨⟨_, hc⟩, h3⟩, rfl⟩
        exact ⟨c, ((Submodule.Quotient.eq _).2 h4).symm⟩
    refine ⟨?_, Module.finite_of_finrank_eq_succ h2, ?_⟩
    · rw [LinearMap.ker_eq_bot.2 hi]
      infer_instance
    · rw [LinearMap.index_of_injective hi, h2]
      rfl
  have h3 := hasLinearIndex_comp h1 (F.submoduleComap W) (k := k + 1)
  rw [add_neg_cancel_right] at h3
  exact h3.symm

/-- The index of a conjugate operator. -/
theorem hasIndexOn_congr (hD : IsLinearMap ℝ fun u : W => D u)
    (hD' : IsLinearMap ℝ fun u : W' => D' u) (e : U ≃ₗ[ℝ] U) (hW : ∀ u, e u ∈ W' ↔ u ∈ W)
    (h : ∀ u ∈ W, D' (e u) = e (D u)) : HasIndexOn W D k ↔ HasIndexOn W' D' k := by
  rw [HasIndexOn, exists_prop_of_true hD, HasIndexOn, exists_prop_of_true hD']
  have h1 : W.map e.toLinearMap = W' := by
    ext u
    rw [Submodule.mem_map_equiv, ← hW, e.apply_symm_apply]
  let e' : W ≃ₗ[ℝ] W' := e.ofSubmodules W W' h1
  have h2 (u : W) : D' (e' u) = e (D u) := h u u.2
  have h3 : (W.comap (hD.mk' _)).map e'.toLinearMap = W'.comap (hD'.mk' _) := by
    ext u
    obtain ⟨u, rfl⟩ := e'.surjective u
    rw [Submodule.mem_map_equiv, e'.symm_apply_apply, Submodule.mem_comap, Submodule.mem_comap]
    exact (hW _).symm.trans (h2 u ▸ Iff.rfl)
  rw [← hasLinearIndex_equiv_comp _ e', ← hasLinearIndex_comp_equiv (e'.ofSubmodules _ _ h3)]
  refine iff_of_eq (congrArg (HasLinearIndex · k) (LinearMap.ext fun u => Subtype.ext ?_))
  exact (h2 u).symm

end FarFloer.Taubes
