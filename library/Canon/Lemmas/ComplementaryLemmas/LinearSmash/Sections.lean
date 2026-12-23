import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Composition
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.OfAction
import Canon.Lemmas.FoundationalLemmas.GeneratedSpectrum

/-!
# Maps `ℒ(n) ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` and families of isometries

The values of a map `ℒ(n) ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` at the composites `u(p) g`, for a compact family `u`
of isometries `U → U`, are the values at `g` of a map to the spectrum of sections of `Y` over `u`.

## Main results

* `ComplementaryLemmas.LinearSmash.continuous_addBundle`: the Thom spaces of two families of isometries map
  to that of their composites.
* `ComplementaryLemmas.LinearSmash.exists_sectionFamily`: the map to the sections.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry imageLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

section Pair

variable {K P : Type u} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace P] [CompactSpace P]
  {D : Type u} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (t : C(K, LinearIsometrySpace D E)) (u : C(P, LinearIsometrySpace E F))

/-- The composites of two families of isometries. -/
def compFamily : C(K × P, LinearIsometrySpace D F) :=
  ⟨fun r => ⟨(u r.2).toLinearIsometry.comp (t r.1).toLinearIsometry⟩,
    continuous_isometry_comp (u.continuous.comp continuous_snd) (t.continuous.comp continuous_fst)⟩

variable {V : Level D} {W : Level E} {S : Level F}
  (hW : ∀ k, (mapIsometry (t k).toLinearIsometry V).1 ≤ W.1)
  (hS : ∀ p, (mapIsometry (u p).toLinearIsometry W).1 ≤ S.1)

/-- The vector `u(p)w + s` of the complement of `u(p)t(k)V`, for `w` in that of `t(k)V` and `s` in
that of `u(p)W`. -/
def addBundle (r : ThomBundle.Bundle t V W × ThomBundle.Bundle u W S) :
    ThomBundle.Bundle (compFamily t u) V S :=
  ⟨((r.1.1.1, r.2.1.1), ⟨u r.2.1.1 (r.1.1.2 : E) + (r.2.1.2 : F),
    add_mem (hS _ ⟨_, r.1.1.2.2, rfl⟩) r.2.1.2.2⟩), by
      rintro _ ⟨v, hv, rfl⟩
      refine (inner_add_right _ _ _).trans ?_
      refine (congrArg₂ (· + ·) (((u r.2.1.1).toLinearIsometry.inner_map_map _ _).trans
        (r.1.2 _ ⟨v, hv, rfl⟩)) (r.2.2 _ ⟨_, hW _ ⟨v, hv, rfl⟩, rfl⟩)).trans (add_zero 0)⟩

theorem continuous_addBundle_coe : Continuous (addBundle t u hW hS) := by
  have : FiniteDimensional ℝ W.1 := W.2
  have h : Continuous fun r : ThomBundle.Bundle t V W × ThomBundle.Bundle u W S =>
      u r.2.1.1 (r.1.1.2 : E) :=
    (continuous_linearIsometrySpace_apply_norm W.1).comp
      ((u.continuous.comp (by fun_prop : Continuous fun r :
        ThomBundle.Bundle t V W × ThomBundle.Bundle u W S => r.2.1.1)).prodMk (by fun_prop))
  exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
    (Continuous.subtype_mk (h.add (by fun_prop)) _)) _

/-- The Thom spaces of two families of isometries map to that of their composites. -/
theorem continuous_addBundle [T2Space K] [T2Space P] :
    Continuous fun q : OnePoint (ThomBundle.Bundle t V W) × OnePoint (ThomBundle.Bundle u W S) =>
      q.1.elim (∞ : OnePoint (ThomBundle.Bundle (compFamily t u) V S)) fun a => q.2.elim ∞ fun b =>
        OnePoint.some (addBundle t u hW hS (a, b)) := by
  have : FiniteDimensional ℝ W.1 := W.2
  have : FiniteDimensional ℝ S.1 := S.2
  have hc := continuous_addBundle_coe t u hW hS
  have hp : Filter.Tendsto (addBundle t u hW hS) (Filter.coclosedCompact _)
      (Filter.coclosedCompact _) := by
    refine (Filter.hasBasis_coclosedCompact.tendsto_iff Filter.hasBasis_coclosedCompact).2
      fun C hC => ⟨_, ⟨hC.1.preimage hc, ?_⟩, fun _ h => h⟩
    obtain ⟨r, hr⟩ := ((hC.2.image (continuous_snd.comp continuous_subtype_val)).isBounded
      ).subset_closedBall (0 : S.1)
    have h₁ := (ThomBundle.isClosed_bundle t V W).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_univ.prod (isCompact_closedBall (0 : W.1) r))
    have h₂ := (ThomBundle.isClosed_bundle u W S).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_univ.prod (isCompact_closedBall (0 : S.1) r))
    refine (h₁.prod h₂).of_isClosed_subset (hC.1.preimage hc) fun q hq => ?_
    have hq' := mem_closedBall_zero_iff.1 (hr ⟨_, hq, rfl⟩)
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real
      (q.2.2 (u q.2.1.1 (q.1.1.2 : E)) ⟨_, q.1.1.2.2, rfl⟩)
    have h' : ‖u q.2.1.1 (q.1.1.2 : E)‖ = ‖q.1.1.2‖ := (u q.2.1.1).toLinearIsometry.norm_map _
    have h'' : ‖u q.2.1.1 (q.1.1.2 : E) + (q.2.1.2 : F)‖ ≤ r := hq'
    have h₃ : ‖(q.2.1.2 : F)‖ = ‖q.2.1.2‖ := rfl
    rw [h', h₃] at h
    refine ⟨⟨trivial, mem_closedBall_zero_iff.2 ?_⟩, trivial, mem_closedBall_zero_iff.2 ?_⟩ <;>
      nlinarith [norm_nonneg q.1.1.2, norm_nonneg q.2.1.2,
        norm_nonneg (u q.2.1.1 (q.1.1.2 : E) + (q.2.1.2 : F))]
  refine ((OnePoint.continuous_map hc hp).comp
    SpectrumGenerators.continuous_onePointSmash).congr ?_
  rintro ⟨a, b⟩
  induction a using OnePoint.rec with
  | infty => rfl
  | coe a => induction b using OnePoint.rec <;> rfl

end Pair

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {n : ℕ}
  {X : Fin n → Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  {Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  (κ : SmashFamily (ContinuousMap.id (LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)) X Y.obj)

/-- The levels `u g(V₁ ⊕ ⋯ ⊕ Vₙ)`. -/
theorem mapIsometry_imageLevel (u : LinearIsometrySpace U U)
    {g : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U} {V : Fin n → Level U} {W : Level U}
    (hW : W.1 = (imageLevel g V).1) : (mapIsometry u.toLinearIsometry W).1 =
      (imageLevel (⟨u.toLinearIsometry.comp g.toLinearIsometry⟩ : LinearIsometrySpace _ U) V).1 :=
  (congrArg (Submodule.map u.toLinearIsometry.toLinearMap) hW).trans (Submodule.map_comp _ _ _).symm

/-- The values of the structure maps at a point of equal levels. -/
theorem structureMap_map_congr {g : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U}
    {V : Fin n → Level U} {W W' S : Level U} (hW : W.1 = (imageLevel g V).1)
    (hW' : W'.1 = (imageLevel g V).1) (h : W.1 ≤ S.1) (h' : W'.1 ≤ S.1)
    (x : ∀ i, (X i).space (V i)) {c : ↥(S.1 ⊓ W.1ᗮ)} {c' : ↥(S.1 ⊓ W'.1ᗮ)} (hc : (c : U) = c') :
    Y.obj.structureMap W S h (κ.map g V W hW x, OnePoint.some c) =
      Y.obj.structureMap W' S h' (κ.map g V W' hW' x, OnePoint.some c') := by
  obtain rfl : W = W' := Subtype.ext (hW.trans hW'.symm)
  obtain rfl : c = c' := Subtype.ext hc
  rfl

section Sections

variable {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  (u : C(P, LinearIsometrySpace U U))

/-- The values at the composites `u(p) t(k)` are continuous on the Thom spaces of the two
families. -/
theorem continuous_composite {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (t : C(K, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)) (V : Fin n → Level U)
    {W S : Level U} (hW : ∀ k, (imageLevel (t k) V).1 ≤ W.1)
    (hS : ∀ p, (mapIsometry (u p).toLinearIsometry W).1 ≤ S.1)
    (x : C(K, ∀ i, (X i).space (V i))) :
    Continuous fun q : OnePoint (ThomBundle.Bundle t (IndexingSet.piLevel V) W) ×
        OnePoint (ThomBundle.Bundle u W S) =>
      q.1.elim (Y.obj.base S) fun a => q.2.elim (Y.obj.base S) fun b =>
        Y.obj.structureMap (imageLevel (compFamily t u (a.1.1, b.1.1)) V) S
          (((mapIsometry_imageLevel (u b.1.1) rfl).symm.le.trans
            (Submodule.map_mono (hW a.1.1))).trans (hS b.1.1))
          (κ.map (compFamily t u (a.1.1, b.1.1)) V _ rfl (x a.1.1),
            OnePoint.some ⟨(addBundle t u hW hS (a, b)).1.2, (addBundle t u hW hS (a, b)).1.2.2,
              (addBundle t u hW hS (a, b)).2⟩) := by
  refine ((κ.continuous_map (K × P) (compFamily t u) V S (fun r =>
    ((mapIsometry_imageLevel (u r.2) rfl).symm.le.trans (Submodule.map_mono (hW r.1))).trans
      (hS r.2)) (x.comp .fst)).comp (continuous_addBundle t u hW hS)).congr ?_
  rintro ⟨a, b⟩
  induction a using OnePoint.rec with
  | infty => rfl
  | coe a => induction b using OnePoint.rec <;> rfl

/-- The values at the composites `u(p) g` are a section. -/
theorem exists_evalLevel_eq (g : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)
    (V : Fin n → Level U) (W : Level U) (hW : W.1 = (imageLevel g V).1)
    (x : ∀ i, (X i).space (V i)) : ∃ s : ThomSection.Level u Y W, ∀ p,
      ThomSection.evalLevel u Y W p s = κ.map ⟨(u p).toLinearIsometry.comp g.toLinearIsometry⟩ V
        (mapIsometry (u p).toLinearIsometry W) (mapIsometry_imageLevel (u p) hW) x := by
  let S := ThomBundle.imageSpan u W
  refine isThomFamily_iff.1 (((continuous_composite κ u (.const PUnit.{u + 1} g) V (W := W) (S := S)
    (fun _ => hW.ge) (ThomBundle.map_le_imageSpan u W) (.const _ x)).comp
      (continuous_const (y := OnePoint.some ⟨(PUnit.unit, 0), zero_mem _⟩) |>.prodMk
        continuous_id)).congr fun q => ?_)
  induction q using OnePoint.rec with
  | infty => rfl
  | coe b =>
    refine structureMap_map_congr κ _ _ _ _ x ?_
    exact (congrArg (· + (b.1.2 : U)) (u b.1.1).toLinearIsometry.map_zero).trans (zero_add _)

/-- A map `ℒ(n) ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` gives one to the sections over a compact family `u` of
isometries, whose value at `g` has the values of the given map at the composites `u(p) g`. -/
theorem exists_sectionFamily :
    ∃ κ' : SmashFamily (ContinuousMap.id (LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)) X
      (ThomSection.sections u Y).obj, ∀ g V W hW x p,
        ThomSection.evalLevel u Y W p (κ'.map g V W hW x) =
          κ.map ⟨(u p).toLinearIsometry.comp g.toLinearIsometry⟩ V
            (mapIsometry (u p).toLinearIsometry W) (mapIsometry_imageLevel (u p) hW) x := by
  choose σ hσ using exists_evalLevel_eq κ u
  refine ⟨{ map := σ
            map_base := fun g V W hW x i hx => ThomSection.level_ext u Y fun p => ?_
            map_structureMap := fun g V V' hV W W' hW hW' h x a b hb =>
              ThomSection.level_ext u Y fun p => ?_
            continuous_map := fun K _ _ _ t V W hW x => ?_ }, hσ⟩
  · exact (hσ g V W hW x p).trans ((κ.map_base _ V _ _ x i hx).trans
      ((ThomSection.eval u Y p).map_base W).symm)
  · refine (hσ g V' W' hW' _ p).trans ?_
    refine Eq.trans ?_ ((ThomSection.eval u Y p).map_structureMap W W' h (σ g V W hW x,
      OnePoint.some b)).symm
    refine Eq.trans ?_ (congrArg (fun y => (Y.obj.pullback (u p).toLinearIsometry).structureMap W W'
      h (y, OnePoint.some b)) (hσ g V W hW x p)).symm
    exact κ.map_structureMap _ V V' hV _ _ _ _ _ x a _ (congrArg (u p) hb)
  · refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    let S := ThomBundle.imageSpan u W
    refine (continuous_composite κ u t V (W := W) (S := S) hW (ThomBundle.map_le_imageSpan u W)
      x).congr ?_
    rintro ⟨a, b⟩
    induction a using OnePoint.rec with
    | infty => rfl
    | coe a =>
      let s : ThomSection.Level u Y W := (ThomSection.sections u Y).obj.structureMap _ W (hW a.1.1)
        (σ (t a.1.1) V _ rfl (x a.1.1), OnePoint.some ⟨a.1.2, a.1.2.2, a.2⟩)
      induction b using OnePoint.rec with
      | infty => exact s.2.symm
      | coe b =>
        refine Eq.trans ?_ (ThomSection.apply_eq_structureMap_evalLevel u Y W s b).symm
        refine Eq.trans ?_ (congrArg (fun y => Y.obj.structureMap _ S
          (ThomBundle.map_le_imageSpan u W b.1.1) (y, OnePoint.some ⟨b.1.2, b.1.2.2, b.2⟩))
            (((ThomSection.eval u Y b.1.1).map_structureMap _ W (hW a.1.1) (σ (t a.1.1) V _ rfl
              (x a.1.1), OnePoint.some ⟨a.1.2, a.1.2.2, a.2⟩)).trans
                (congrArg (fun y => (Y.obj.pullback (u b.1.1).toLinearIsometry).structureMap _ W
                  (hW a.1.1) (y, OnePoint.some ⟨a.1.2, a.1.2.2, a.2⟩))
                    (hσ (t a.1.1) V _ rfl (x a.1.1) b.1.1)))).symm
        refine Eq.trans ?_ (Y.obj.structureMap_trans _ _ _ _ _ _ _ _).symm
        exact structureMap_map_congr κ _ _ _ _ _ rfl

end Sections

end ComplementaryLemmas.LinearSmash
