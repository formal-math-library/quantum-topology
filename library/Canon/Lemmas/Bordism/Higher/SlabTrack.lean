import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Bordism.Higher.SlabSquare

/-!
# Tracks of levels in families of bordisms

A family of bordisms cut along one direction is restricted to moving heights and moving points of
the simplex. Where the height lies in a cutting interval, or moves while the point of the simplex
rests, the track is a manifold submersed onto its parameters.

## Main definitions

* `HigherBord.trackMap L h q`: the map to the space of the family that heights `h` and points `q` of
  the simplex give.

## Main results

* `HigherBord.PBordSimplex.isSubmersiveOnAt_track`: the track submerses onto its parameters over the
  cutting intervals.
* `HigherBord.PBordSimplex.isSubmersiveOnAt_track_of_moving`: the track is a manifold where the
  height moves.
-/

open Set Function
open scoped ContDiff

namespace HigherBord

variable {r k l : ℕ} {K : Fin 1 → ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map to the space of a family of bordisms that a height `h` and a point `q` of the simplex
give, both depending on parameters. The last coordinate of `ℝ^(r+1)` moves out of the simplex. -/
def trackMap (L : E ≃L[ℝ] (Fin (r + 1) → ℝ) × B) (h : B → ℝ) (q : B → ExtSimplex l) (z : E) :
    Ambient r 1 l :=
  (fun i => (L z).1 i.castSucc, fun _ => h (L z).2,
    (q (L z).2).1 + (L z).1 (Fin.last r) • (Pi.single 0 1 : Fin (l + 1) → ℝ))

variable {L : E ≃L[ℝ] (Fin (r + 1) → ℝ) × B} {h : B → ℝ} {q : B → ExtSimplex l}

/-- The map of heights and points of the simplex is smooth. -/
theorem contDiff_trackMap (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun b => (q b).1) :
    ContDiff ℝ ∞ (trackMap L h q) := by
  have h1 : ContDiff ℝ ∞ fun z => (L z).1 := contDiff_fst.comp L.contDiff
  have h2 : ContDiff ℝ ∞ fun z => (L z).2 := contDiff_snd.comp L.contDiff
  exact (contDiff_pi.2 fun i : Fin r => contDiff_pi.1 h1 i.castSucc).prodMk
    ((contDiff_pi.2 fun _ => hh.comp h2).prodMk
      ((hq.comp h2).add ((contDiff_pi.1 h1 (Fin.last r)).smul contDiff_const)))

/-- The derivative of the map of heights and points of the simplex. -/
theorem fderiv_trackMap (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun b => (q b).1) (z e : E) :
    fderiv ℝ (trackMap L h q) z e = (fun i => (L e).1 i.castSucc,
      fun _ => fderiv ℝ h (L z).2 (L e).2, fderiv ℝ (fun b => (q b).1) (L z).2 (L e).2 +
        (L e).1 (Fin.last r) • (Pi.single 0 1 : Fin (l + 1) → ℝ)) := by
  have h1 := (L.hasFDerivAt (x := z)).fst
  have h2 := (L.hasFDerivAt (x := z)).snd
  have hh' := ((hh.differentiable (by simp)) (L z).2).hasFDerivAt.comp z h2
  have hq' := ((hq.differentiable (by simp)) (L z).2).hasFDerivAt.comp z h2
  have h3 : HasFDerivAt (trackMap L h q) _ z :=
    (hasFDerivAt_pi.2 fun i : Fin r => hasFDerivAt_pi'.1 h1 i.castSucc).prodMk
      ((hasFDerivAt_pi.2 fun _ : Fin 1 => hh').prodMk
        (hq'.add ((hasFDerivAt_pi'.1 h1 (Fin.last r)).smul_const _)))
  rw [h3.fderiv]
  rfl

/-- The velocities of a point of the simplex have coordinate sum zero. -/
theorem fderiv_mem_simplexDirection (hq : ContDiff ℝ ∞ fun b => (q b).1) (b v : B) :
    fderiv ℝ (fun b => (q b).1) b v ∈ simplexDirection l := by
  have h := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    hasFDerivAt_pi'.1 ((hq.differentiable (by simp)) b).hasFDerivAt i
  have h1 : (fun b => ∑ i, (q b).1 i) = fun _ => 1 := funext fun b => (q b).2
  rw [h1] at h
  have h2 := DFunLike.congr_fun (h.unique (hasFDerivAt_const 1 b)) v
  simpa [simplexDirection] using h2

/-- The track of heights `h` and points `q` of the simplex in a family `S` of subsets of
`ℝ^∞ × ℝ`, as a subset of `ℝ^R` times the space of parameters. -/
def track {R : ℕ} (L : E ≃L[ℝ] (Fin R → ℝ) × B) (h : B → ℝ) (q : B → ExtSimplex l)
    (S : Set (TotalInf 1 l)) : Set E :=
  {z | (extendZero R (L z).1, (fun _ => h (L z).2), q (L z).2) ∈ S}

/-- A vector of `ℝ^(r+1)` lies in `ℝ^r` when its last coordinate is zero. -/
theorem extendZero_eq_extendZero_succ_iff {v : Fin r → ℝ} {u : Fin (r + 1) → ℝ} :
    extendZero r v = extendZero (r + 1) u ↔ u (Fin.last r) = 0 ∧ v = fun i => u i.castSucc := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [extendZero_succ u h, h']⟩
  have h0 : u (Fin.last r) = 0 := by
    have h1 := congrFun h r
    simp only [extendZero, lt_irrefl, dite_false, Nat.lt_succ_self, dite_true] at h1
    exact h1.symm
  exact ⟨h0, extendZero_injective r (h.trans (extendZero_succ u h0))⟩

/-- The point of a family of bordisms in `ℝ^r` that a point of a track is. -/
theorem exists_of_mem_track {σ : PBordSimplex r (1 + k) 1 K l} {z : E}
    (hz : z ∈ track L h q (Total.toInf '' σ.M)) :
    ∃ x ∈ σ.M, x.toAmbient = trackMap L h q z ∧ x.2 = ((fun _ => h (L z).2), q (L z).2) := by
  obtain ⟨x, hx, hxz⟩ := hz
  obtain ⟨h0, h1⟩ := extendZero_eq_extendZero_succ_iff.1 (congrArg Prod.fst hxz)
  have h2 : x.2 = ((fun _ => h (L z).2), q (L z).2) := congrArg Prod.snd hxz
  have h3 : x.2.1 = fun _ => h (L z).2 := congrArg Prod.fst h2
  refine ⟨x, hx, Prod.ext h1 (Prod.ext h3 ?_), h2⟩
  show x.2.2.1 = (q (L z).2).1 + (L z).1 (Fin.last r) • (Pi.single 0 1 : Fin (l + 1) → ℝ)
  rw [h0, zero_smul, add_zero, h2]

/-- The track in a family of bordisms in `ℝ^r` is a preimage. -/
theorem track_eq_preimage (σ : PBordSimplex r (1 + k) 1 K l) (h : B → ℝ) (q : B → ExtSimplex l) :
    track L h q (Total.toInf '' σ.M) = trackMap L h q ⁻¹' (Total.toAmbient '' σ.M) := by
  refine Set.ext fun z => ⟨fun hz => ?_, ?_⟩
  · obtain ⟨x, hx, hxz, -⟩ := exists_of_mem_track hz
    exact ⟨x, hx, hxz⟩
  · rintro ⟨x, hx, hxz⟩
    have h1 : x.2.2.1 = (q (L z).2).1 + (L z).1 (Fin.last r) • (Pi.single 0 1 : Fin (l + 1) → ℝ) :=
      congrArg (fun y : Ambient r 1 l => y.2.2) hxz
    have h0 : (L z).1 (Fin.last r) = 0 := by
      have h2 := x.2.2.2
      rw [h1] at h2
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum, (q (L z).2).2] using h2
    rw [h0, zero_smul, add_zero] at h1
    exact ⟨x, hx, Prod.ext (extendZero_eq_extendZero_succ_iff.2
      ⟨h0, congrArg (fun y : Ambient r 1 l => y.1) hxz⟩)
        (Prod.ext (congrArg (fun y : Ambient r 1 l => y.2.1) hxz) (Subtype.ext h1))⟩

/-- The track over a compact set of parameters, with heights in the box, is compact. -/
theorem isCompact_track (σ : PBordSimplex r (1 + k) 1 K l) (hh : Continuous h) (hq : Continuous q)
    {Q : Set B} (hQ : IsCompact Q)
    (hbox : ∀ b ∈ Q, (σ.I 0).a 0 (q b) < h b ∧ h b < (σ.I 0).b (Fin.last (K 0)) (q b)) :
    IsCompact {z ∈ track L h q (Total.toInf '' σ.M) | (L z).2 ∈ Q} := by
  have hg : Continuous fun b => ((fun _ : Fin 1 => h b), q b) :=
    (continuous_pi fun _ => hh).prodMk hq
  have hM := σ.proper _ (by
    rintro _ ⟨b, hb, rfl⟩ i
    rw [Subsingleton.elim i 0]
    exact hbox b hb) (hQ.image hg)
  have hC := ((hM.prod hQ).inter_right (isClosed_eq (continuous_snd.comp continuous_fst)
    (hg.comp continuous_snd))).image (f := fun y : Total r 1 l × B =>
      L.symm (Fin.snoc y.1.1 0, y.2)) (by
        refine L.symm.continuous.comp (Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd)
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using continuous_const
        · simp only [Fin.snoc_castSucc]
          exact (continuous_apply i).comp (continuous_fst.comp continuous_fst))
  convert hC using 1
  refine Set.ext fun z => ⟨fun ⟨⟨x, hx, hxz⟩, hz⟩ => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := extendZero_eq_extendZero_succ_iff.1 (congrArg Prod.fst hxz)
    have h2 : x.2 = ((fun _ => h (L z).2), q (L z).2) := congrArg Prod.snd hxz
    refine ⟨(x, (L z).2), ⟨⟨⟨hx, _, hz, h2.symm⟩, hz⟩, h2⟩, L.injective ?_⟩
    rw [L.apply_symm_apply]
    refine Prod.ext (funext fun i => ?_) rfl
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [h0]
    · simp [h1]
  · rintro ⟨⟨x, b⟩, ⟨⟨⟨hx, -⟩, hb⟩, hxb⟩, rfl⟩
    have hb' : (L (L.symm (Fin.snoc x.1 0, b))).2 = b := by rw [L.apply_symm_apply]
    refine ⟨⟨x, hx, Prod.ext (extendZero_eq_extendZero_succ_iff.2 ?_) ?_⟩, hb'.symm ▸ hb⟩
    · rw [L.apply_symm_apply]
      simp
    · rw [hb']
      exact hxb

variable [FiniteDimensional ℝ B] {M : Set (Ambient r 1 l)}

/-- Where a family submerses onto heights and the simplex, its track submerses onto the
parameters. -/
theorem isSubmersiveOnAt_track (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun b => (q b).1) {z : E}
    (hz : IsSubmersiveOnAt (1 + k + l) M (cutProj r 1 l 0) (Submodule.prod ⊤ (simplexDirection l))
      (trackMap L h q z)) :
    IsSubmersiveOnAt (k + Module.finrank ℝ B) (trackMap L h q ⁻¹' M)
      (LinearMap.snd ℝ (Fin (r + 1) → ℝ) B ∘ₗ (L : E →ₗ[ℝ] (Fin (r + 1) → ℝ) × B)) ⊤ z := by
  refine hz.preimage_contDiff (contDiff_trackMap hh hq) ?_ (fun K hK y => ?_) (fun K hK w' _ => ?_)
    fun _ _ => trivial
  · rw [L.toLinearEquiv.finrank_eq]
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    ring
  · obtain ⟨v, hv, hvy⟩ := hK (fun _ => y.2.1 0, y.2.2 - (∑ i, y.2.2 i) • Pi.single 0 1)
      ⟨trivial, by simp [simplexDirection, ← Finset.mul_sum]⟩
    have h1 : v.2.1 0 = y.2.1 0 := congrFun (congrArg Prod.fst hvy) ⟨0, le_rfl⟩
    have h2 : v.2.2 = y.2.2 - (∑ i, y.2.2 i) • Pi.single 0 1 := congrArg Prod.snd hvy
    refine ⟨L.symm (Fin.snoc (y.1 - v.1) (∑ i, y.2.2 i), 0), v, hv, ?_⟩
    rw [fderiv_trackMap hh hq, L.apply_symm_apply]
    refine Prod.ext (funext fun i => by simp) (Prod.ext (funext fun i => ?_) ?_)
    · simp [Subsingleton.elim i 0, h1]
    · simp [h2]
  · obtain ⟨v, hv, hvw⟩ := hK (fun _ => fderiv ℝ h (L z).2 w',
      fderiv ℝ (fun b => (q b).1) (L z).2 w') ⟨trivial, fderiv_mem_simplexDirection hq _ _⟩
    have h1 : v.2.1 0 = fderiv ℝ h (L z).2 w' := congrFun (congrArg Prod.fst hvw) ⟨0, le_rfl⟩
    have h2 : v.2.2 = fderiv ℝ (fun b => (q b).1) (L z).2 w' := congrArg Prod.snd hvw
    refine ⟨L.symm (Fin.snoc v.1 0, w'), ?_, by simp⟩
    rw [fderiv_trackMap hh hq, L.apply_symm_apply]
    convert hv using 1
    refine Prod.ext (funext fun i => by simp) (Prod.ext (funext fun i => ?_) ?_)
    · simp [Subsingleton.elim i 0, h1]
    · simp [h2]

/-- Where the height moves while the point of the simplex rests, the track submerses onto the
directions in which it does not move. -/
theorem isSubmersiveOnAt_track_of_moving (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun b => (q b).1)
    {z : E} (hz : IsSubmersiveOnAt (1 + k + l) M (simplexProj r 1 l) (simplexDirection l)
      (trackMap L h q z)) {b : B} (hb : fderiv ℝ h (L z).2 b ≠ 0)
    (hb' : fderiv ℝ (fun b => (q b).1) (L z).2 b = 0) {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : B →ₗ[ℝ] G} (hp : Surjective p) (hpb : p b = 0) :
    IsSubmersiveOnAt (k + Module.finrank ℝ B) (trackMap L h q ⁻¹' M)
      (p ∘ₗ LinearMap.snd ℝ (Fin (r + 1) → ℝ) B ∘ₗ (L : E →ₗ[ℝ] (Fin (r + 1) → ℝ) × B)) ⊤ z := by
  refine hz.preimage_contDiff (contDiff_trackMap hh hq) ?_ (fun K hK y => ?_) (fun K hK w' _ => ?_)
    fun _ _ => trivial
  · rw [L.toLinearEquiv.finrank_eq]
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    ring
  · obtain ⟨v, hv, hvy⟩ := hK (y.2.2 - (∑ i, y.2.2 i) • Pi.single 0 1)
      (by simp [simplexDirection, ← Finset.mul_sum])
    have h2 : v.2.2 = y.2.2 - (∑ i, y.2.2 i) • Pi.single 0 1 := hvy
    refine ⟨L.symm (Fin.snoc (y.1 - v.1) (∑ i, y.2.2 i),
      ((y.2.1 0 - v.2.1 0) / fderiv ℝ h (L z).2 b) • b), v, hv, ?_⟩
    rw [fderiv_trackMap hh hq, L.apply_symm_apply]
    refine Prod.ext (funext fun i => by simp) (Prod.ext (funext fun i => ?_) ?_)
    · simp [Subsingleton.elim i 0, hb]
    · simp [h2, hb']
  · obtain ⟨w, rfl⟩ := hp w'
    obtain ⟨v, hv, hvw⟩ := hK (fderiv ℝ (fun b => (q b).1) (L z).2 w)
      (fderiv_mem_simplexDirection hq _ _)
    have h2 : v.2.2 = fderiv ℝ (fun b => (q b).1) (L z).2 w := hvw
    refine ⟨L.symm (Fin.snoc v.1 0,
      w + ((v.2.1 0 - fderiv ℝ h (L z).2 w) / fderiv ℝ h (L z).2 b) • b), ?_, by simp [hpb]⟩
    rw [fderiv_trackMap hh hq, L.apply_symm_apply]
    convert hv using 1
    refine Prod.ext (funext fun i => by simp) (Prod.ext (funext fun i => ?_) ?_)
    · simp [Subsingleton.elim i 0, hb]
    · simp [h2, hb']

/-- The height `c` lies in one of the intervals at the point `s` of the simplex. -/
def IntSimplex.IsCut {m : ℕ} (I : IntSimplex m l) (c : ℝ) (s : ExtSimplex l) : Prop :=
  ∃ j, I.a j s ≤ c ∧ c ≤ I.b j s

namespace PBordSimplex

variable (σ : PBordSimplex r (1 + k) 1 K l)

/-- The track submerses onto its parameters where the height is cut. -/
theorem isSubmersiveOnAt_track (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun b => (q b).1) {z : E}
    (hz : z ∈ track L h q (Total.toInf '' σ.M)) (hc : (σ.I 0).IsCut (h (L z).2) (q (L z).2)) :
    IsSubmersiveOnAt (k + Module.finrank ℝ B) (track L h q (Total.toInf '' σ.M))
      (LinearMap.snd ℝ (Fin (r + 1) → ℝ) B ∘ₗ (L : E →ₗ[ℝ] (Fin (r + 1) → ℝ) × B)) ⊤ z := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨x, hx, hxz, hx2⟩ := exists_of_mem_track hz
  rw [track_eq_preimage]
  refine HigherBord.isSubmersiveOnAt_track hh hq (hxz ▸ σ.cut_submersive 0 j x hx ?_ ?_) <;>
    rw [hx2]
  exacts [hj.1, hj.2]

/-- Where the height moves while the point of the simplex rests, the track submerses onto the
directions in which it does not move. -/
theorem isSubmersiveOnAt_track_of_moving (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun b => (q b).1)
    {z : E} (hz : z ∈ track L h q (Total.toInf '' σ.M)) {b : B} (hb : fderiv ℝ h (L z).2 b ≠ 0)
    (hb' : fderiv ℝ (fun b => (q b).1) (L z).2 b = 0) {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : B →ₗ[ℝ] G} (hp : Surjective p) (hpb : p b = 0) :
    IsSubmersiveOnAt (k + Module.finrank ℝ B) (track L h q (Total.toInf '' σ.M))
      (p ∘ₗ LinearMap.snd ℝ (Fin (r + 1) → ℝ) B ∘ₗ (L : E →ₗ[ℝ] (Fin (r + 1) → ℝ) × B)) ⊤ z := by
  obtain ⟨x, hx, hxz, -⟩ := exists_of_mem_track hz
  rw [track_eq_preimage]
  exact HigherBord.isSubmersiveOnAt_track_of_moving hh hq (hxz ▸ σ.submersion x hx) hb hb' hp hpb

/-- **Tracks over an interval.** Heights in the box, which are cut or move while the point of the
simplex rests, and are cut at both ends, give a slab. -/
theorem isRegularSlab_track {h : ℝ → ℝ} {q : ℝ → ExtSimplex l} (hh : ContDiff ℝ ∞ h)
    (hq : ContDiff ℝ ∞ fun b => (q b).1) (hbox : ∀ s ∈ Icc (0 : ℝ) 1,
      (σ.I 0).a 0 (q s) < h s ∧ h s < (σ.I 0).b (Fin.last (K 0)) (q s))
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, (σ.I 0).IsCut (h s) (q s) ∨
      s ∈ Ioo (0 : ℝ) 1 ∧ fderiv ℝ h s 1 ≠ 0 ∧ fderiv ℝ (fun b => (q b).1) s 1 = 0) :
    IsRegularSlab k (track (ContinuousLinearEquiv.refl ℝ ((Fin (r + 1) → ℝ) × ℝ)) h q
      (Total.toInf '' σ.M)) 0 1 := by
  refine ⟨isCompact_track σ hh.continuous (continuous_induced_rng.2 hq.continuous) isCompact_Icc
    hbox, fun y hy hys => ?_⟩
  rcases hcut y.2 hys with hc | ⟨hs, hb, hb'⟩
  · obtain ⟨-, c, F, hcd, hF, -, hsurj⟩ := σ.isSubmersiveOnAt_track hh hq hy hc
    obtain ⟨w, hw, hw1⟩ := hsurj 1 trivial
    refine ⟨c, F, ?_, hF, fun _ => ⟨w, hw, hw1⟩⟩
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at hcd
    omega
  · obtain ⟨-, c, F, hcd, hF, -⟩ := σ.isSubmersiveOnAt_track_of_moving hh hq hy hb hb'
      (p := (0 : ℝ →ₗ[ℝ] Unit)) (fun _ => ⟨0, rfl⟩) rfl
    refine ⟨c, F, ?_, hF, fun h => ?_⟩
    · simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at hcd
      omega
    · rcases h with h | h
      exacts [absurd h hs.1.ne', absurd h hs.2.ne]

/-- **Tracks over a square.** Heights in the box, which are cut or move in the first direction while
the point of the simplex rests, and are cut along two sides, give a family of slabs. -/
theorem slabFamily_track {h : ℝ × ℝ → ℝ} {q : ℝ × ℝ → ExtSimplex l} (hh : ContDiff ℝ ∞ h)
    (hq : ContDiff ℝ ∞ fun b => (q b).1)
    (hbox : ∀ b : ℝ × ℝ, b.1 ∈ Icc (0 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 →
      (σ.I 0).a 0 (q b) < h b ∧ h b < (σ.I 0).b (Fin.last (K 0)) (q b))
    (hcut : ∀ b : ℝ × ℝ, b.1 ∈ Icc (0 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 → (σ.I 0).IsCut (h b) (q b) ∨
      b.1 ∈ Ioo (0 : ℝ) 1 ∧ fderiv ℝ h b (1, 0) ≠ 0 ∧ fderiv ℝ (fun b => (q b).1) b (1, 0) = 0) :
    SlabFamily (track (ContinuousLinearEquiv.prodAssoc ℝ (Fin (r + 1) → ℝ) ℝ ℝ) h q
      (Total.toInf '' σ.M)) := by
  set L := ContinuousLinearEquiv.prodAssoc ℝ (Fin (r + 1) → ℝ) ℝ ℝ
  refine ⟨isCompact_track (L := L) σ hh.continuous (continuous_induced_rng.2 hq.continuous)
    (isCompact_Icc.prod isCompact_Icc) fun b hb => hbox b hb.1 hb.2, fun y hy hs ht => ?_,
    fun y hy hs ht => ?_⟩
  · rcases hcut (L y).2 hs ht with hc | ⟨-, hb, hb'⟩
    · obtain ⟨-, c, F, -, hF, -⟩ := σ.isSubmersiveOnAt_track hh hq hy hc
      exact ⟨c, F, hF⟩
    · obtain ⟨-, c, F, -, hF, -⟩ := σ.isSubmersiveOnAt_track_of_moving hh hq hy hb hb'
        (p := (0 : ℝ × ℝ →ₗ[ℝ] Unit)) (fun _ => ⟨0, rfl⟩) rfl
      exact ⟨c, F, hF⟩
  · rcases hcut (L y).2 hs ht with hc | ⟨hs', hb, hb'⟩
    · let P : ((Fin (r + 1) → ℝ) × ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
        (ContinuousLinearMap.snd ℝ (Fin (r + 1) → ℝ) (ℝ × ℝ)).comp
          (L : ((Fin (r + 1) → ℝ) × ℝ) × ℝ →L[ℝ] (Fin (r + 1) → ℝ) × (ℝ × ℝ))
      have hs : IsSubmersiveOnAt (k + Module.finrank ℝ (ℝ × ℝ)) (track L h q (Total.toInf '' σ.M))
          (P : ((Fin (r + 1) → ℝ) × ℝ) × ℝ →ₗ[ℝ] ℝ × ℝ) ⊤ y := σ.isSubmersiveOnAt_track hh hq hy hc
      obtain ⟨X, U, hU, hyU, hX, hXt⟩ := hs.exists_tangent_lift (S := ℝ)
        (fun _ _ _ _ => trivial) (W := fun _ => ContinuousLinearMap.inr ℝ ℝ ℝ)
        (.of_forall fun _ => contDiffAt_const) fun _ _ => trivial
      have hX1 := hX.clm_apply (contDiffOn_const (c := (1 : ℝ)))
      refine ⟨fun z => (((X z 1).1.1, 0), (X z 1).2), U, hU, hyU, ?_, fun z hz =>
        ⟨fun hz' => ?_, fun _ => rfl⟩⟩
      · exact (hX1.fst.fst.prodMk contDiffOn_const).prodMk hX1.snd
      · obtain ⟨h1, h2⟩ := hXt z hz hz' 1
        have h3 : (X z 1).1.2 = 0 := congrArg Prod.fst h2
        have h4 : (X z 1).2 = 1 := congrArg Prod.snd h2
        have h5 : (((X z 1).1.1, (0 : ℝ)), (X z 1).2) = X z 1 :=
          Prod.ext (Prod.ext rfl h3.symm) rfl
        exact ⟨(congrArg (IsTangent _ z) h5).mpr h1, h4⟩
    · let P : ((Fin (r + 1) → ℝ) × ℝ) × ℝ →L[ℝ] ℝ :=
        ContinuousLinearMap.snd ℝ ((Fin (r + 1) → ℝ) × ℝ) ℝ
      have hs : IsSubmersiveOnAt (k + Module.finrank ℝ (ℝ × ℝ)) (track L h q (Total.toInf '' σ.M))
          (P : ((Fin (r + 1) → ℝ) × ℝ) × ℝ →ₗ[ℝ] ℝ) ⊤ y :=
        σ.isSubmersiveOnAt_track_of_moving hh hq hy hb hb' (p := LinearMap.snd ℝ ℝ ℝ)
          (fun t => ⟨(0, t), rfl⟩) rfl
      obtain ⟨X, U, hU, hyU, hX, hXt⟩ := hs.exists_tangent_lift (S := ℝ)
        (fun _ _ _ _ => trivial) (W := fun _ => ContinuousLinearMap.id ℝ ℝ)
        (.of_forall fun _ => contDiffAt_const) fun _ _ => trivial
      exact ⟨fun z => X z 1, U, hU, hyU, hX.clm_apply contDiffOn_const, fun z hz =>
        ⟨fun hz' => hXt z hz hz' 1, fun h => absurd hs' h⟩⟩

end PBordSimplex

end HigherBord
