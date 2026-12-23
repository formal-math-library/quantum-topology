import Canon.Lemmas.CobordismProgram.InfiniteLoop.Families
import Canon.Lemmas.CobordismProgram.InfiniteLoop.JoinCube
import Canon.Lemmas.CobordismProgram.KanLifts
import Canon.Lemmas.CobordismProgram.Realization.SimplexCube
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge
import Canon.Lemmas.CobordismProgram.StableGluing.Bijective

/-!
# Stable weak equivalences are the maps inverted by stabilisation

A map of spectra lifts stably exactly when it induces weak equivalences of the infinite loop
spaces of all the shifts: a family of loops over a simplex is a map of a cube.  So the maps
bijective on stable homotopy groups are those that the stabilisation sends to level weak
equivalences.

## Main results

* `CobordismProgram.isWeakEquivalence_simplicialStabilisation_map`: the stabilisation of a stable
  weak equivalence is a level weak equivalence.
* `CobordismProgram.weakEquivalences_of_isWeakEquivalence_simplicialStabilisation_map`: the
  converse.
-/

open CategoryTheory Limits HigherCat MonoidalCategory CartesianMonoidalCategory Simplicial Set
open SequentialSpectrum CobordismProgram.StableGluing
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram

variable {E E' : SequentialSpectrum.{0}} (f : E ⟶ E')

/-- A solvable problem at the index `N + k` is solvable for the shift by `N` at the index `k`. -/
theorem solvable_spectrumShiftMap (N : ℕ) {K m : ℕ} {γ : (Fin m → I) → E.space K}
    {H : (Fin m → I) → E'.space K} (h : Solvable f (fun _ => univ) K m γ H) :
    ∀ k, N + k = K → ∀ (γ' : (Fin m → I) → E.space (N + k))
      (H' : (Fin m → I) → E'.space (N + k)), HEq γ γ' → HEq H H' →
      Solvable (spectrumShiftMap f N) (fun _ => univ) k m γ' H' := by
  induction h with
  | @solved K m γ H S =>
    rintro k rfl γ' H' hγ hH
    obtain rfl := eq_of_heq hγ
    obtain rfl := eq_of_heq hH
    obtain ⟨S⟩ := S
    exact .solved ⟨⟨S.lift, S.homotopy, S.continuous_lift, S.continuous_homotopy,
      S.homotopy_zero, S.homotopy_one, S.lift_boundary, S.homotopy_boundary, fun _ => trivial⟩⟩
  | @suspended K m γ H _ ih =>
    rintro k rfl γ' H' hγ hH
    obtain rfl := eq_of_heq hγ
    obtain rfl := eq_of_heq hH
    exact .suspended (ih (k + 1) rfl _ _ HEq.rfl HEq.rfl)

/-- A solvable problem of a shift is a solvable problem. -/
theorem solvable_of_spectrumShiftMap (N : ℕ) {k m : ℕ}
    {γ : (Fin m → I) → (spectrumShift E N).space k}
    {H : (Fin m → I) → (spectrumShift E' N).space k}
    (h : Solvable (spectrumShiftMap f N) (fun _ => univ) k m γ H) :
    Solvable f (fun _ => univ) (N + k) m γ H := by
  induction h with
  | solved S =>
    obtain ⟨S⟩ := S
    exact .solved ⟨⟨S.lift, S.homotopy, S.continuous_lift, S.continuous_homotopy,
      S.homotopy_zero, S.homotopy_one, S.lift_boundary, S.homotopy_boundary, fun _ => trivial⟩⟩
  | suspended _ ih => exact .suspended ih

/-- A shift of a map which lifts stably lifts stably. -/
theorem liftsStably_spectrumShiftMap (N : ℕ) (hf : LiftsStably f fun _ => univ) :
    LiftsStably (spectrumShiftMap f N) fun _ => univ :=
  fun k m γ H hγ hH _ hfac => solvable_spectrumShiftMap f N
    (hf (N + k) m γ H hγ hH (fun _ => trivial) hfac) k rfl γ H HEq.rfl HEq.rfl

section Families

variable {l : ℕ} (ψ : SSet.toTop.obj (Δ[l] : SSet.{0}) ≃ₜ (Fin l → I))
  (hψ : ∀ p, ψ p ∈ Cube.boundary (Fin l) ↔
    p ∈ range (SSet.toTop.map (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).ι))

include hψ in
/-- A stably solvable problem of a family of loops over a simplex gives a lift in the infinite
loop space up to a homotopy which is constant on the boundary. -/
theorem exists_lift_of_solvable {k m : ℕ} {γ : (Fin m → I) → E.space k}
    {H : (Fin m → I) → E'.space k} (h : Solvable f (fun _ => univ) k m γ H) :
    ∀ (e : Fin k ⊕ Fin l ≃ Fin m) (a : SSet.toTop.obj (∂Δ[l] : SSet.{0}) ⟶ loopStage E k)
      (b : SSet.toTop.obj (Δ[l] : SSet.{0}) ⟶ loopStage E' k),
      a ≫ loopStageMap f k = SSet.toTop.map ∂Δ[l].ι ≫ b →
      (∀ q x, (fun i => x (e (.inr i))) = ψ (SSet.toTop.map ∂Δ[l].ι q) →
        γ x = a q fun i => x (e (.inl i))) →
      (∀ x, (fun i => x (e (.inl i))) ∈ Cube.boundary (Fin k) → γ x = E.base k) →
      (∀ x, H x = b (ψ.symm fun i => x (e (.inr i))) fun i => x (e (.inl i))) →
      ∃ (L : (Δ[l] : SSet.{0}) ⟶ infiniteLoop.obj E)
        (G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ infiniteLoop.obj E'),
        ∂Δ[l].ι ≫ L = familyMap a ∧ SSet.ι₀ ≫ G = familyMap b ∧
        SSet.ι₁ ≫ G = L ≫ infiniteLoop.map f ∧
        ∂Δ[l].ι ▷ Δ[1] ≫ G = fst _ _ ≫ familyMap a ≫ infiniteLoop.map f := by
  induction h with
  | @solved k m γ H S =>
    obtain ⟨S⟩ := S
    intro e a b hab hγa hγ0 hH
    let J : C(SSet.toTop.obj (Δ[l] : SSet.{0}) × (Fin k → I), Fin m → I) :=
      (joinCube e).comp ⟨fun p => (p.2, ψ p.1),
        continuous_snd.prodMk (ψ.continuous.comp continuous_fst)⟩
    have hJl : ∀ p, (fun i => J p (e (.inl i))) = p.2 := fun p => joinCube_inl e _
    have hJr : ∀ p, (fun i => J p (e (.inr i))) = ψ p.1 := fun p => joinCube_inr e _
    have hJv : ∀ s v, v ∈ Cube.boundary (Fin k) → J (s, v) ∈ Cube.boundary (Fin m) :=
      fun s v hv => joinCube_mem_boundary e (Or.inl hv)
    have hJs : ∀ q v, J (SSet.toTop.map ∂Δ[l].ι q, v) ∈ Cube.boundary (Fin m) :=
      fun q v => joinCube_mem_boundary e (Or.inr ((hψ _).2 ⟨q, rfl⟩))
    have hHb : ∀ s v, H (J (s, v)) = b s v := fun s v => by
      rw [hH, hJl, hJr, ψ.symm_apply_apply]
    let gen : ∀ {P : Type} [TopologicalSpace P] (D : SequentialSpectrum.{0})
        (g : C(P × (Fin k → I), D.space k)),
        (∀ q v, v ∈ Cube.boundary (Fin k) → g (q, v) = D.base k) → C(P, loopStage D k) :=
      fun D g hg => ⟨fun q => ⟨g.curry q, fun v hv => hg q v hv⟩,
        g.curry.continuous.subtype_mk _⟩
    let A : SSet.toTop.obj (Δ[l] : SSet.{0}) ⟶ loopStage E k := TopCat.ofHom <|
      gen E ((⟨S.lift, S.continuous_lift⟩ : C(_, _)).comp J) fun s v hv =>
        (S.lift_boundary _ (hJv s v hv)).trans (hγ0 _ ((hJl (s, v)).symm ▸ hv))
    let F : C(SSet.toTop.obj (Δ[l] : SSet.{0}) × I, loopStage E' k) :=
      gen E' ((⟨S.homotopy, S.continuous_homotopy⟩ : C(_, _)).comp
        ⟨fun p => (p.1.2, J (p.1.1, p.2)), (continuous_snd.comp continuous_fst).prodMk
          (J.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))⟩)
        fun q v hv => (S.homotopy_boundary _ _ (hJv q.1 v hv)).trans
          ((hHb _ _).trans ((b q.1).2 v hv))
    let π := Realization.prodInterval (Δ[l] : SSet.{0})
    refine ⟨familyMap A, familyMap (TopCat.ofHom (F.comp (π : C(_, _)))), ?_, ?_, ?_, ?_⟩
    · rw [comp_familyMap]
      refine congrArg familyMap (ConcreteCategory.hom_ext _ _ fun q => GenLoop.ext _ _ fun v => ?_)
      exact (S.lift_boundary _ (hJs q v)).trans
        ((hγa q _ (hJr (SSet.toTop.map ∂Δ[l].ι q, v))).trans
          (congrArg (a q) (hJl (SSet.toTop.map ∂Δ[l].ι q, v))))
    · rw [comp_familyMap]
      refine congrArg familyMap (ConcreteCategory.hom_ext _ _ fun p => GenLoop.ext _ _ fun v => ?_)
      change S.homotopy ((π (SSet.toTop.map SSet.ι₀ p)).2,
        J ((π (SSet.toTop.map SSet.ι₀ p)).1, v)) = _
      rw [← Realization.prodInterval_symm_zero, Homeomorph.apply_symm_apply]
      exact (S.homotopy_zero _).trans (hHb p v)
    · rw [comp_familyMap, familyMap_map]
      refine congrArg familyMap (ConcreteCategory.hom_ext _ _ fun p => GenLoop.ext _ _ fun v => ?_)
      change S.homotopy ((π (SSet.toTop.map SSet.ι₁ p)).2,
        J ((π (SSet.toTop.map SSet.ι₁ p)).1, v)) = _
      rw [← Realization.prodInterval_symm_one, Homeomorph.apply_symm_apply]
      exact S.homotopy_one _
    · rw [familyMap_map, comp_familyMap, comp_familyMap, hab]
      refine congrArg familyMap (ConcreteCategory.hom_ext _ _ fun p => GenLoop.ext _ _ fun v => ?_)
      change S.homotopy ((π (SSet.toTop.map _ p)).2, J ((π (SSet.toTop.map _ p)).1, v)) = _
      rw [Realization.prodInterval_naturality]
      exact (S.homotopy_boundary _ _ (hJs _ v)).trans (hHb _ v)
  | @suspended k m γ H _ ih =>
    intro e a b hab hγa hγ0 hH
    obtain ⟨L, G, h₁, h₂, h₃, h₄⟩ := ih (succSplit e) (a ≫ loopStageSucc E k)
      (b ≫ loopStageSucc E' k)
      (by rw [Category.assoc, loopStageMap_succ, reassoc_of% hab])
      (fun q x hx => congrArg (fun z => E.structMap k (x 0, z))
        (hγa q (fun i => x i.succ) hx))
      (fun x hx => by
        obtain ⟨i, hi⟩ := hx
        induction i using Fin.cases with
        | zero => exact suspend_end γ hi
        | succ i =>
          exact (congrArg (fun z => E.structMap k (x 0, z))
            (hγ0 (fun i => x i.succ) ⟨i, hi⟩)).trans (E.structMap_base k _))
      (fun x => congrArg (fun z => E'.structMap k (x 0, z)) (hH fun i => x i.succ))
    exact ⟨L, G, h₁.trans (familyMap_succ a), h₂.trans (familyMap_succ b), h₃,
      h₄.trans (by rw [familyMap_succ])⟩

end Families

open Classical in
/-- A map which lifts stably gives a weak equivalence of infinite loop spaces. -/
theorem isWeakEquivalence_infiniteLoop_map_of_liftsStably (hf : LiftsStably f fun _ => univ) :
    IsWeakEquivalence (infiniteLoop.map f) := by
  refine KanLifts.isWeakEquivalence_of_lifts _ fun l u τ huτ => ?_
  obtain ⟨ψ, hψ⟩ := Realization.exists_simplex_cube.{0} l
  obtain ⟨p, u', rfl⟩ := exists_familyMap_eq u
  obtain ⟨q, τ', rfl⟩ := exists_familyMap_eq τ
  rw [familyMap_map, comp_familyMap] at huτ
  obtain ⟨n, ⟨hp, hq⟩, hn⟩ := (((Filter.eventually_ge_atTop p).and
    (Filter.eventually_ge_atTop q)).and (eventually_familyMap_eq _ _ huτ)).exists
  let a := u' ≫ loopStageTrans E hp
  let b := τ' ≫ loopStageTrans E' hq
  have hab : a ≫ loopStageMap f n = SSet.toTop.map ∂Δ[l].ι ≫ b := by
    have h := hn hp hq
    rw [Category.assoc, loopStageMap_trans f hp, Category.assoc] at h
    simpa only [a, b, Category.assoc] using h
  let ι' := SSet.toTop.map (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).ι
  have hι : Topology.IsClosedEmbedding ι' := Realization.isClosedEmbedding_toTop_map _
  let e := finSumFinEquiv (m := n) (n := l)
  let γ : (Fin (n + l) → I) → E.space n := fun x =>
    Function.extend ι' (fun s => a s fun i => x (e (.inl i))) (fun _ => E.base n)
      (ψ.symm fun i => x (e (.inr i)))
  let H : (Fin (n + l) → I) → E'.space n := fun x =>
    b (ψ.symm fun i => x (e (.inr i))) fun i => x (e (.inl i))
  have hr : Continuous fun x : Fin (n + l) → I => ψ.symm fun i => x (e (.inr i)) :=
    ψ.symm.continuous.comp (continuous_pi fun i => continuous_apply _)
  have hl : Continuous fun (x : Fin (n + l) → I) i => x (e (.inl i)) :=
    continuous_pi fun i => continuous_apply _
  have hγs : ∀ x s, ι' s = ψ.symm (fun i => x (e (.inr i))) →
      γ x = a s fun i => x (e (.inl i)) := fun x s hs => by
    simp only [γ, ← hs]
    exact hι.injective.extend_apply _ _ _
  have hγ0 : ∀ x, (fun i => x (e (.inl i))) ∈ Cube.boundary (Fin n) →
      γ x = E.base n := fun x hx => by
    by_cases hs : ∃ s, ι' s = ψ.symm (fun i => x (e (.inr i)))
    · obtain ⟨s, hs⟩ := hs
      rw [hγs x s hs]
      exact (a s).2 _ hx
    · exact Function.extend_apply' _ _ _ hs
  have hsplit : Cube.boundary (Fin (n + l)) ⊆ {x | ψ.symm (fun i => x (e (.inr i))) ∈
      range ι'} ∪ {x | (fun i => x (e (.inl i))) ∈ Cube.boundary (Fin n)} := by
    rintro x ⟨i, hi⟩
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · exact Or.inr ⟨j, hi⟩
    · exact Or.inl ((hψ _).1 (by rw [ψ.apply_symm_apply]; exact ⟨j, hi⟩))
  have hγc : ContinuousOn γ (Cube.boundary (Fin (n + l))) := by
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
      (hι.isClosed_range.preimage hr) ((isClosed_cubeBoundary n).preimage hl)) hsplit
    · rw [continuousOn_iff_continuous_domRestrict]
      let j := hι.toIsEmbedding.toHomeomorph
      refine ((continuous_eval.comp ((a.hom.continuous.comp (j.symm.continuous.comp
        ((hr.comp continuous_subtype_val).subtype_mk fun x => x.2))).prodMk
          (hl.comp continuous_subtype_val)))).congr fun x => ?_
      exact (hγs x.1 _ (congrArg Subtype.val (j.apply_symm_apply ⟨_, x.2⟩))).symm
    · exact continuousOn_const.congr fun x hx => hγ0 x hx
  have hHc : Continuous H := continuous_eval.comp ((b.hom.continuous.comp hr).prodMk hl)
  have hfac : ∀ x ∈ Cube.boundary (Fin (n + l)), Hom.app f n (γ x) = H x := fun x hx => by
    rcases hsplit hx with ⟨s, hs⟩ | hv
    · rw [hγs x s hs]
      refine (congrArg (fun φ : SSet.toTop.obj (∂Δ[l] : SSet.{0}) ⟶ loopStage E' n =>
        φ s fun i => x (e (.inl i))) hab).trans ?_
      exact congrArg (fun z => b z fun i => x (e (.inl i))) hs
    · rw [hγ0 x hv, f.app_base]
      exact ((b _).2 _ hv).symm
  obtain ⟨L, G, h₁, h₂, h₃, h₄⟩ := exists_lift_of_solvable f ψ hψ
    (hf n (n + l) γ H hγc hHc (fun _ => trivial) hfac) e a b hab
    (fun s x hx => hγs x s (by rw [hx, ψ.symm_apply_apply])) hγ0 fun _ => rfl
  exact ⟨L, G, h₁.trans (familyMap_map_homOfLE u' hp), h₂.trans (familyMap_map_homOfLE τ' hq),
    h₃, h₄.trans (by rw [familyMap_map_homOfLE])⟩

/-- The stabilisation of a spectrum carries the maps of infinite loop spaces of the shifts to the
maps of the simplicial stabilisation. -/
theorem infiniteLoop_map_stabilisationBridge (n : ℕ) :
    infiniteLoop.map (spectrumShiftMap f n) ≫ (stabilisationBridge.app E').app n =
      (stabilisationBridge.app E).app n ≫ (simplicialStabilisation.map f).app n :=
  congrArg (fun φ => SSet.Spectrum.Hom.app φ n) (stabilisationBridge.naturality f)

/-- **Stable weak equivalences are inverted by stabilisation**: a map bijective on stable homotopy
groups gives weak equivalences at every level. -/
theorem isWeakEquivalence_simplicialStabilisation_map (hf : weakEquivalences f) (n : ℕ) :
    IsWeakEquivalence ((simplicialStabilisation.map f).app n) := by
  have := isIso_stabilisationBridge_app E n
  have := isIso_stabilisationBridge_app E' n
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso ((stabilisationBridge.app E).app n)) ?_
  refine (congrArg IsWeakEquivalence (infiniteLoop_map_stabilisationBridge f n)).mp ?_
  exact (isWeakEquivalence_infiniteLoop_map_of_liftsStably _
    (liftsStably_spectrumShiftMap f n (liftsStably_of_weakEquivalence f hf))).comp
      (isWeakEquivalence_of_isIso ((stabilisationBridge.app E').app n))

/-- The problem of a family of loops at a stage: the families, read as maps of larger cubes. -/
def IsSolvableFamily {l : ℕ} (ψ : SSet.toTop.obj (Δ[l] : SSet.{0}) ≃ₜ (Fin l → I)) (k : ℕ)
    (a : SSet.toTop.obj (∂Δ[l] : SSet.{0}) ⟶ loopStage E k)
    (b : SSet.toTop.obj (Δ[l] : SSet.{0}) ⟶ loopStage E' k) : Prop :=
  ∀ (m : ℕ) (e : Fin k ⊕ Fin l ≃ Fin m) (γ : (Fin m → I) → E.space k)
    (H : (Fin m → I) → E'.space k),
    (∀ q x, (fun i => x (e (.inr i))) = ψ (SSet.toTop.map ∂Δ[l].ι q) →
      γ x = a q fun i => x (e (.inl i))) →
    (∀ x, (fun i => x (e (.inl i))) ∈ Cube.boundary (Fin k) → γ x = E.base k) →
    (∀ x, H x = b (ψ.symm fun i => x (e (.inr i))) fun i => x (e (.inl i))) →
      Solvable f (fun _ => univ) k m γ H

/-- A family whose suspension is solvable is solvable. -/
theorem IsSolvableFamily.of_succ {l : ℕ}
    {ψ : SSet.toTop.obj (Δ[l] : SSet.{0}) ≃ₜ (Fin l → I)} {k : ℕ}
    {a : SSet.toTop.obj (∂Δ[l] : SSet.{0}) ⟶ loopStage E k}
    {b : SSet.toTop.obj (Δ[l] : SSet.{0}) ⟶ loopStage E' k}
    (h : IsSolvableFamily f ψ (k + 1) (a ≫ loopStageSucc E k) (b ≫ loopStageSucc E' k)) :
    IsSolvableFamily f ψ k a b := fun m e γ H hγa hγ0 hH =>
  .suspended (h (m + 1) (succSplit e) (suspend γ) (suspend H)
    (fun q x hx => congrArg (fun z => E.structMap k (x 0, z))
      (hγa q (fun i => x i.succ) hx))
    (fun x hx => by
      obtain ⟨i, hi⟩ := hx
      induction i using Fin.cases with
      | zero => exact suspend_end γ hi
      | succ i =>
        exact (congrArg (fun z => E.structMap k (x 0, z))
          (hγ0 (fun i => x i.succ) ⟨i, hi⟩)).trans (E.structMap_base k _))
    fun x => congrArg (fun z => E'.structMap k (x 0, z)) (hH fun i => x i.succ))

/-- A family solvable at a later stage is solvable. -/
theorem IsSolvableFamily.of_le {l : ℕ}
    {ψ : SSet.toTop.obj (Δ[l] : SSet.{0}) ≃ₜ (Fin l → I)} {k n : ℕ} (hk : k ≤ n)
    {a : SSet.toTop.obj (∂Δ[l] : SSet.{0}) ⟶ loopStage E k}
    {b : SSet.toTop.obj (Δ[l] : SSet.{0}) ⟶ loopStage E' k}
    (h : IsSolvableFamily f ψ n (a ≫ loopStageTrans E hk) (b ≫ loopStageTrans E' hk)) :
    IsSolvableFamily f ψ k a b := by
  induction n, hk using Nat.le_induction with
  | base => simpa only [loopStageTrans_refl, Category.comp_id] using h
  | succ n hk ih =>
    refine ih (IsSolvableFamily.of_succ f ?_)
    simpa only [Category.assoc, ← loopStageTrans_succ, loopStageTrans_trans] using h

/-- A family with a lift and a homotopy relative to the boundary is solvable. -/
theorem isSolvableFamily_of_lift {l : ℕ} (ψ : SSet.toTop.obj (Δ[l] : SSet.{0}) ≃ₜ (Fin l → I))
    (hψ : ∀ p, ψ p ∈ Cube.boundary (Fin l) ↔ p ∈ range (SSet.toTop.map ∂Δ[l].ι)) {k : ℕ}
    (a : SSet.toTop.obj (∂Δ[l] : SSet.{0}) ⟶ loopStage E k)
    (b A : SSet.toTop.obj (Δ[l] : SSet.{0}) ⟶ loopStage E' k)
    (L : SSet.toTop.obj (Δ[l] : SSet.{0}) ⟶ loopStage E k)
    (G : SSet.toTop.obj ((Δ[l] : SSet.{0}) ⊗ Δ[1]) ⟶ loopStage E' k)
    (hA : A = L ≫ loopStageMap f k) (hL : SSet.toTop.map ∂Δ[l].ι ≫ L = a)
    (hG₀ : SSet.toTop.map SSet.ι₀ ≫ G = b) (hG₁ : SSet.toTop.map SSet.ι₁ ≫ G = A)
    (hG : SSet.toTop.map (∂Δ[l].ι ▷ Δ[1]) ≫ G =
      SSet.toTop.map (fst _ _) ≫ a ≫ loopStageMap f k) :
    IsSolvableFamily f ψ k a b := by
  intro m e γ H hγa hγ0 hH
  let π := Realization.prodInterval (Δ[l] : SSet.{0})
  have hr : Continuous fun x : Fin m → I => ψ.symm fun i => x (e (.inr i)) :=
    ψ.symm.continuous.comp (continuous_pi fun i => continuous_apply _)
  have hl : Continuous fun (x : Fin m → I) i => x (e (.inl i)) :=
    continuous_pi fun i => continuous_apply _
  have hG₀' : ∀ p, G (π.symm (p, 0)) = b p := fun p => by
    rw [Realization.prodInterval_symm_zero, ← hG₀]
    rfl
  have hG₁' : ∀ p v, G (π.symm (p, 1)) v = Hom.app f k (L p v) := fun p v => by
    rw [Realization.prodInterval_symm_one]
    exact congrArg (fun φ : _ ⟶ loopStage E' k => φ p v) (hG₁.trans hA)
  have hG' : ∀ q s v, G (π.symm (SSet.toTop.map ∂Δ[l].ι q, s)) v = Hom.app f k (a q v) := by
    intro q s v
    rw [Realization.prodInterval_symm_naturality]
    refine (congrArg (fun φ : _ ⟶ loopStage E' k =>
      φ ((Realization.prodInterval _).symm (q, s)) v) hG).trans ?_
    exact congrArg (fun z => Hom.app f k (a z v))
      (congrArg Prod.fst ((Realization.prodInterval _).apply_symm_apply (q, s)))
  refine .solved ⟨⟨fun x => L (ψ.symm fun i => x (e (.inr i))) fun i => x (e (.inl i)),
    fun p => G (π.symm (ψ.symm fun i => p.2 (e (.inr i)), p.1)) fun i => p.2 (e (.inl i)),
    continuous_eval.comp ((L.hom.continuous.comp hr).prodMk hl),
    continuous_eval.comp ((G.hom.continuous.comp (π.symm.continuous.comp
      ((hr.comp continuous_snd).prodMk continuous_fst))).prodMk (hl.comp continuous_snd)),
    fun x => (congrArg (fun z : loopStage E' k => z fun i => x (e (.inl i)))
      (hG₀' _)).trans (hH x).symm,
    fun x => hG₁' _ _, fun x hx => ?_, fun s x hx => ?_, fun _ => trivial⟩⟩
  all_goals obtain ⟨i, hi⟩ := hx; obtain ⟨j | j, rfl⟩ := e.surjective i
  · exact ((L _).2 _ ⟨j, hi⟩).trans (hγ0 x ⟨j, hi⟩).symm
  · obtain ⟨q, hq⟩ := (hψ (ψ.symm fun i => x (e (.inr i)))).1
      (by rw [ψ.apply_symm_apply]; exact ⟨j, hi⟩)
    rw [hγa q x (by rw [hq, ψ.apply_symm_apply]), ← hq, ← hL]
    rfl
  · exact ((G _).2 _ ⟨j, hi⟩).trans (((b _).2 _ ⟨j, hi⟩).symm.trans (hH x).symm)
  · obtain ⟨q, hq⟩ := (hψ (ψ.symm fun i => x (e (.inr i)))).1
      (by rw [ψ.apply_symm_apply]; exact ⟨j, hi⟩)
    rw [hH, ← hq, hG', ← hG' q 0, hG₀']

/-- A map whose shifts give weak equivalences of infinite loop spaces lifts stably. -/
theorem liftsStably_of_isWeakEquivalence_infiniteLoop_map
    (hf : ∀ N : ℕ, IsWeakEquivalence (infiniteLoop.map (spectrumShiftMap f N))) :
    LiftsStably f fun _ => univ := by
  intro k m γ H hγ hH _ hfac
  refine solvable_of_spectrumShiftMap (k := 0) f k (γ := γ) (H := H) ?_
  obtain ⟨ψ, hψ⟩ := Realization.exists_simplex_cube.{0} m
  let S := spectrumShift E k
  let S' := spectrumShift E' k
  let g : S ⟶ S' := spectrumShiftMap f k
  have hc : Continuous fun q => γ (ψ (SSet.toTop.map ∂Δ[m].ι q)) :=
    hγ.comp_continuous (ψ.continuous.comp (SSet.toTop.map ∂Δ[m].ι).hom.continuous)
      fun q => (hψ _).2 ⟨q, rfl⟩
  let a₀ : SSet.toTop.obj (∂Δ[m] : SSet.{0}) ⟶ loopStage S 0 := TopCat.ofHom
    ⟨fun q => ⟨ContinuousMap.const _ (γ (ψ (SSet.toTop.map ∂Δ[m].ι q))),
      fun _ ⟨i, _⟩ => i.elim0⟩, (ContinuousMap.continuous_const'.comp hc).subtype_mk _⟩
  let b₀ : SSet.toTop.obj (Δ[m] : SSet.{0}) ⟶ loopStage S' 0 := TopCat.ofHom
    ⟨fun p => ⟨ContinuousMap.const _ (H (ψ p)), fun _ ⟨i, _⟩ => i.elim0⟩,
      (ContinuousMap.continuous_const'.comp (hH.comp ψ.continuous)).subtype_mk _⟩
  suffices h : IsSolvableFamily g ψ 0 a₀ b₀ from
    h m (Equiv.emptySum _ _) γ H (fun q x hx => congrArg γ hx) (fun _ ⟨i, _⟩ => i.elim0)
      fun x => congrArg H (ψ.apply_symm_apply fun i => x i).symm
  have hab : familyMap a₀ ≫ infiniteLoop.map g = ∂Δ[m].ι ≫ familyMap b₀ := by
    rw [familyMap_map, comp_familyMap]
    exact congrArg familyMap (ConcreteCategory.hom_ext _ _ fun q => GenLoop.ext _ _ fun _ =>
      hfac _ ((hψ _).2 ⟨q, rfl⟩))
  obtain ⟨L, T, hL, hT₀, hT₁, hT⟩ := KanLifts.exists_lift_homotopy_rel _ (hf k) _ _ _ hab
  obtain ⟨p, L', rfl⟩ := exists_familyMap_eq L
  obtain ⟨r, T', rfl⟩ := exists_familyMap_eq T
  rw [comp_familyMap] at hL hT₀
  rw [comp_familyMap, familyMap_map] at hT₁
  rw [comp_familyMap, familyMap_map, comp_familyMap] at hT
  obtain ⟨n, ⟨hp, hr⟩, e₁, e₂, e₃, e₄⟩ := (((Filter.eventually_ge_atTop p).and
    (Filter.eventually_ge_atTop r)).and ((eventually_familyMap_eq _ _ hL).and
      ((eventually_familyMap_eq _ _ hT₀).and ((eventually_familyMap_eq _ _ hT₁).and
        (eventually_familyMap_eq _ _ hT))))).exists
  refine IsSolvableFamily.of_le g n.zero_le (isSolvableFamily_of_lift g ψ hψ _ _ _
    (L' ≫ loopStageTrans S hp) (T' ≫ loopStageTrans S' hr) rfl ?_ ?_ ?_ ?_)
  · exact (Category.assoc _ _ _).symm.trans (e₁ hp n.zero_le)
  · exact (Category.assoc _ _ _).symm.trans (e₂ hr n.zero_le)
  · refine (Category.assoc _ _ _).symm.trans ((e₃ hr hp).trans ?_)
    rw [Category.assoc, Category.assoc, loopStageMap_trans g hp]
  · refine (Category.assoc _ _ _).symm.trans ((e₄ hr n.zero_le).trans ?_)
    rw [Category.assoc, Category.assoc, Category.assoc, loopStageMap_trans g n.zero_le]

/-- **A map inverted by stabilisation is a stable weak equivalence.** -/
theorem weakEquivalences_of_isWeakEquivalence_simplicialStabilisation_map
    (hf : ∀ n, IsWeakEquivalence ((simplicialStabilisation.map f).app n)) :
    weakEquivalences f := by
  refine (weakEquivalences_iff_liftsStably f).2
    (liftsStably_of_isWeakEquivalence_infiniteLoop_map f fun n => ?_)
  have := isIso_stabilisationBridge_app E n
  have := isIso_stabilisationBridge_app E' n
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_isIso ((stabilisationBridge.app E').app n)) ?_
  refine (congrArg IsWeakEquivalence (infiniteLoop_map_stabilisationBridge f n)).mpr ?_
  exact (isWeakEquivalence_of_isIso ((stabilisationBridge.app E).app n)).comp (hf n)

end CobordismProgram
