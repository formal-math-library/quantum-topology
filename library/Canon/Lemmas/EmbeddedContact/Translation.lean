/-
Translations of curves, currents and indices, and changes of the structure off a current.
-/
import Canon.EmbeddedContact.Index

/-!
# Translations and changes of the almost complex structure

The curves, the currents and their index are invariant under translation along `ℝ`, and depend on
the almost complex structure only at the points of the current and of the orbits at its ends.

## Main results

* `EmbeddedContact.HasECHIndex.translate`.
* `EmbeddedContact.HasECHIndex.congr_structure`.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J J' : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- A parametrisation moved by `c` in the `ℝ` direction. -/
def Parametrisation.shift (v : Parametrisation M) (c : ℝ) : Parametrisation M :=
  { v with map := fun z => ((v.map z).1 + c, (v.map z).2) }

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The shift does not change the differential of the height. -/
theorem heightDeriv_shift (v : Parametrisation M) (c : ℝ) (z : v.Domain) :
    (v.shift c).heightDeriv z = v.heightDeriv z := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (v.map z').1) z
  · exact (h.hasMFDerivAt.add (hasMFDerivAt_const c z)).mfderiv.trans (add_zero _)
  · have h' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (v.map z').1 + c) z := fun e =>
      h (by simpa [Pi.add_def] using e.add (mdifferentiableAt_const (c := -c)))
    exact (mfderiv_zero_of_not_mdifferentiableAt h').trans
      (mfderiv_zero_of_not_mdifferentiableAt h).symm

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The shift has the translated image. -/
theorem image_shift (v : Parametrisation M) (c : ℝ) :
    (v.shift c).image = (fun q : ℝ × M => (q.1 + c, q.2)) '' v.image := by
  show (fun z => ((v.map z).1 + c, (v.map z).2)) '' v.interior = _
  rw [Parametrisation.image, image_image]

/-- A shifted curve is a curve. -/
theorem Parametrisation.IsCurve.shift {v : Parametrisation M} (h : v.IsCurve α J) (c : ℝ) :
    (v.shift c).IsCurve α J := by
  obtain ⟨hc, hT, hconn, hM, hs, hhol, hend, z, hz, hone, himm⟩ := h
  refine ⟨hc, hT, hconn, hM,
    fun x hx => ((hs x hx).fst.add contMDiffWithinAt_const).prodMk (hs x hx).snd,
    fun y hy h' => ?_, fun p hp => ?_, z, hz,
    fun y hy e => hone y hy ?_, fun h' e =>
      himm h' ((congrArg (fun L : ℂ →L[ℝ] ℝ => L h') (heightDeriv_shift v c z)).symm.trans e)⟩
  · obtain ⟨h1, h2⟩ := hhol y hy h'
    exact ⟨(congrArg (fun L : ℂ →L[ℝ] ℝ => L _) (heightDeriv_shift v c y)).trans h1, h2⟩
  · obtain ⟨σ, C, m, hm, γ, T, a, hγ, hC, ht, hW⟩ := hend p hp
    refine ⟨σ, C, m, hm, γ, T, a, hγ, hC,
      (tendsto_atTop_add_const_right _ (((σ : ℤ) : ℝ) * c) ht).congr fun q => ?_, hW⟩
    exact (mul_add _ _ _).symm
  · exact Prod.ext (add_right_cancel (congrArg Prod.fst e :)) (congrArg Prod.snd e :)

/-- A shift keeps the ends. -/
theorem Parametrisation.IsEnd.shift {v : Parametrisation M} {p : v.Domain} {σ : ℤˣ} {C : Set M}
    {m : ℕ} (h : v.IsEnd α p σ C m) (c : ℝ) : (v.shift c).IsEnd α p σ C m := by
  obtain ⟨hm, γ, T, a, hγ, hC, ht, hW⟩ := h
  refine ⟨hm, γ, T, a, hγ, hC,
    (tendsto_atTop_add_const_right _ (((σ : ℤ) : ℝ) * c) ht).congr fun q => ?_, hW⟩
  exact (mul_add _ _ _).symm

/-- A shift keeps the orbit sets of the ends. -/
theorem Parametrisation.HasEnds.shift {v : Parametrisation M} {P N : Set M →₀ ℕ}
    (h : v.HasEnds α P N) (c : ℝ) : (v.shift c).HasEnds α P N := by
  obtain ⟨σ, C, k, hend, hP, hN⟩ := h
  exact ⟨σ, C, k, fun z hz => (hend z hz).shift c, hP, hN⟩

/-- A shift keeps a framed surface. -/
theorem IsFramedSurface.shift {v : Parametrisation M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (h : IsFramedSurface α ψ v) (c : ℝ) : IsFramedSurface α ψ (v.shift c) := by
  obtain ⟨hM, hc, hT, hs, hend⟩ := h
  refine ⟨hM, hc, hT,
    fun x hx => ((hs x hx).fst.add contMDiffWithinAt_const).prodMk (hs x hx).snd, fun p hp => ?_⟩
  obtain ⟨σ, C, m, he, hrest⟩ := hend p hp
  exact ⟨σ, C, m, he.shift c, hrest⟩

/-- A shift keeps the relative Chern number. -/
theorem HasRelativeChernNumber.shift {v : Parametrisation M} {n : ℤ}
    {ψ : (x : M) → TangentSpace (𝓡 3) x} (h : HasRelativeChernNumber α ψ v n) (c : ℝ) :
    HasRelativeChernNumber α ψ (v.shift c) n :=
  ⟨h.1.shift c, h.2⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differentials of a map moved by `c`. -/
theorem pairDeriv_shift {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (g : D → ℝ × M)
    (c : ℝ) (z : D) :
    pairDeriv (fun y => ((g y).1 + c, (g y).2)) z = pairDeriv g z := by
  funext h
  refine Prod.ext ?_ rfl
  show (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (g y).1 + c) z) h = _
  by_cases hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (g y).1) z
  · exact congrArg (fun L : ℂ →L[ℝ] ℝ => L h)
      ((hd.hasMFDerivAt.add (hasMFDerivAt_const c z)).mfderiv.trans (add_zero _))
  · have h' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (g y).1 + c) z := fun e =>
      hd (by simpa [Pi.add_def] using e.add (mdifferentiableAt_const (c := -c)))
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L h) ((mfderiv_zero_of_not_mdifferentiableAt h').trans
      (mfderiv_zero_of_not_mdifferentiableAt hd).symm)

/-- Shifting both surfaces keeps the relative intersection number. -/
theorem HasRelativeIntersection.shift {v w : Parametrisation M} {q : ℤ}
    {ψ : (x : M) → TangentSpace (𝓡 3) x} (h : HasRelativeIntersection α ψ v w q) (c : ℝ) :
    HasRelativeIntersection α ψ (v.shift c) (w.shift c) q := by
  obtain ⟨hv, hw, P, hP, hP0, hPd, hev⟩ := h
  refine ⟨hv.shift c, hw.shift c, P, hP, hP0, hPd, hev.mono fun ε => ?_⟩
  rintro ⟨g, S, ⟨hg, K, H, hK, hKi, hH, h01, hout⟩, hS, hne, hsum⟩
  have hsign : ∀ r : v.Domain × w.Domain,
      intersectionSign α (v.shift c).map (fun y => ((g y).1 + c, (g y).2)) r.1 r.2 =
        intersectionSign α v.map g r.1 r.2 := fun r => by
    show SignType.sign (volume α (v.map r.1).2
      ![pairDeriv (fun y => ((v.map y).1 + c, (v.map y).2)) r.1 1,
        pairDeriv (fun y => ((v.map y).1 + c, (v.map y).2)) r.1 Complex.I,
        pairDeriv (fun y => ((g y).1 + c, (g y).2)) r.2 1,
        pairDeriv (fun y => ((g y).1 + c, (g y).2)) r.2 Complex.I]) =
      intersectionSign α v.map g r.1 r.2
    rw [pairDeriv_shift, pairDeriv_shift]
    rfl
  refine ⟨fun y => ((g y).1 + c, (g y).2), S,
    ⟨fun x hx => ((hg x hx).fst.add contMDiffWithinAt_const).prodMk (hg x hx).snd, K,
      fun t y => ((H t y).1 + c, (H t y).2), hK,
      hKi, (hH.fst.add continuousOn_const).prodMk hH.snd,
      fun y hy => ⟨?_, ?_⟩, fun t ht y hy => ?_⟩, ?_, fun r hr => (hsign r).symm ▸ hne r hr,
    (Finset.sum_congr rfl fun r _ => hsign r).trans hsum⟩
  · simp [(h01 y hy).1, Parametrisation.shift]
  · simp [(h01 y hy).2]
  · simp [hout t ht y hy, Parametrisation.shift]
  · refine hS.trans ?_
    ext r
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
    · simp [Parametrisation.shift, e]
    · exact Prod.ext (add_right_cancel (congrArg Prod.fst e :)) (congrArg Prod.snd e :)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Translation by `c` of a set. -/
theorem translate_injective (c : ℝ) :
    Function.Injective fun S : Set (ℝ × M) => (fun q : ℝ × M => (q.1 + c, q.2)) '' S :=
  Set.image_injective.2 fun _ _ e =>
    Prod.ext (add_right_cancel (congrArg Prod.fst e :)) (congrArg Prod.snd e :)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The translate of a current takes the value of the current. -/
theorem translate_apply (c : ℝ) (𝒞 : Set (ℝ × M) →₀ ℕ) (S : Set (ℝ × M)) :
    EmbeddedContact.translate c 𝒞 ((fun q : ℝ × M => (q.1 + c, q.2)) '' S) = 𝒞 S :=
  Finsupp.mapDomain_apply (translate_injective c) 𝒞 S

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Translations compose. -/
theorem translate_translate_neg (c : ℝ) (𝒞 : Set (ℝ × M) →₀ ℕ) :
    EmbeddedContact.translate c (EmbeddedContact.translate (-c) 𝒞) = 𝒞 := by
  rw [EmbeddedContact.translate, EmbeddedContact.translate, ← Finsupp.mapDomain_comp]
  refine (congrArg (Finsupp.mapDomain · 𝒞) (funext fun S => ?_)).trans Finsupp.mapDomain_id
  simp [Function.comp_apply, image_image]

/-- The components of a translated current are the translated components. -/
theorem Parametrises.translate {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
    {v : ↥𝒞.support → Parametrisation M} (h : Parametrises α J p m 𝒞 v) (c : ℝ) :
    ∃ e : ↥(EmbeddedContact.translate c 𝒞).support ≃ ↥𝒞.support,
      (∀ S : ↥(EmbeddedContact.translate c 𝒞).support,
        EmbeddedContact.translate c 𝒞 (S : Set (ℝ × M)) = 𝒞 (e S : Set (ℝ × M))) ∧
        Parametrises α J p m (EmbeddedContact.translate c 𝒞) fun S => (v (e S)).shift c := by
  classical
  set T := fun S : Set (ℝ × M) => (fun q : ℝ × M => (q.1 + c, q.2)) '' S with hT
  obtain ⟨hcv, him, P, N, hends, hp, hm⟩ := h
  set 𝒟 := EmbeddedContact.translate c 𝒞
  have hsupp : 𝒟.support = 𝒞.support.image T :=
    Finsupp.mapDomain_support_of_injective (translate_injective c) 𝒞
  have hex : ∀ S : ↥(EmbeddedContact.translate c 𝒞).support,
      ∃ R : ↥𝒞.support, T R = S := fun S => by
    obtain ⟨R, hR, e⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 hsupp _).1 S.2)
    exact ⟨⟨R, hR⟩, e⟩
  choose back hback using hex
  let e : ↥𝒟.support ≃ ↥𝒞.support :=
    { toFun := back
      invFun := fun R => ⟨T R, (Finset.ext_iff.1 hsupp _).2 (Finset.mem_image_of_mem T R.2)⟩
      left_inv := fun S => Subtype.ext (hback S)
      right_inv := fun R => Subtype.ext (translate_injective c (hback _)) }
  have hval : ∀ S : ↥𝒟.support, 𝒟 (S : Set (ℝ × M)) = 𝒞 (e S : Set (ℝ × M)) := fun S => by
    conv_lhs => rw [← hback S]
    exact translate_apply c 𝒞 _
  refine ⟨e, hval, fun S => (hcv _).shift c, fun S => by rw [image_shift, him]; exact hback S,
    fun S => P (e S), fun S => N (e S), fun S => (hends _).shift c, ?_, ?_⟩
  · simp only [hval]
    exact hp.trans (e.sum_comp fun R => 𝒞 (R : Set (ℝ × M)) • P R).symm
  · simp only [hval]
    exact hm.trans (e.sum_comp fun R => 𝒞 (R : Set (ℝ × M)) • N R).symm

/-- **The index is invariant under translation.** -/
theorem HasECHIndex.translate {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {I : ℤ}
    (h : HasECHIndex α J p m 𝒞 I) (c : ℝ) :
    HasECHIndex α J p m (EmbeddedContact.translate c 𝒞) I := by
  obtain ⟨hJ, ψ, hψ, hker, v, hv, d, q, n, hd, hq, hn, hI⟩ := h
  obtain ⟨e, hval, hv'⟩ := hv.translate c
  refine ⟨hJ, ψ, hψ, hker, fun S => (v (e S)).shift c, hv', fun S => d (e S),
    fun S R => q (e S) (e R), n, fun S => (hd _).shift c, fun S R => (hq _ _).shift c, hn, ?_⟩
  rw [hI]
  simp only [indexValue, hval]
  congr 2
  · exact (e.sum_comp fun R => (𝒞 (R : Set (ℝ × M)) : ℤ) * d R).symm
  · refine (e.sum_comp fun R => ∑ R' : ↥𝒞.support,
      (𝒞 (R : Set (ℝ × M)) : ℤ) * (𝒞 (R' : Set (ℝ × M)) : ℤ) * q R R').symm.trans ?_
    exact Finset.sum_congr rfl fun S _ => (e.sum_comp fun R' =>
      (𝒞 (e S : Set (ℝ × M)) : ℤ) * (𝒞 (R' : Set (ℝ × M)) : ℤ) * q (e S) R').symm

/-- The index is that of every translate. -/
theorem hasECHIndex_translate_iff {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {I : ℤ} (c : ℝ) :
    HasECHIndex α J p m (EmbeddedContact.translate c 𝒞) I ↔ HasECHIndex α J p m 𝒞 I :=
  ⟨fun h => by
    have := h.translate (-c)
    have e := translate_translate_neg (-c) 𝒞
    rw [neg_neg] at e
    rwa [e] at this, fun h => h.translate c⟩

/-- A curve depends on the structure only at its points. -/
theorem Parametrisation.IsCurve.congr_structure {v : Parametrisation M} (h : v.IsCurve α J)
    (hJ : ∀ q ∈ v.image, J q.2 = J' q.2) : v.IsCurve α J' := by
  obtain ⟨hc, hT, hconn, hM, hs, hhol, hrest⟩ := h
  refine ⟨hc, hT, hconn, hM, hs, fun z hz h' => ?_, hrest⟩
  obtain ⟨h1, h2⟩ := hhol z hz h'
  exact ⟨h1, fun w => by rw [← hJ _ ⟨z, hz, rfl⟩]; exact h2 w⟩

/-- The linearised flow in a frame depends on the structure only along the trajectory. -/
theorem framedFlow_congr {ψ : (x : M) → TangentSpace (𝓡 3) x} {φ : ℝ → M → M} {x : M}
    (hx : J x = J' x) (hφ : ∀ t, J (φ t x) = J' (φ t x)) :
    framedFlow α J ψ φ x = framedFlow α J' ψ φ x :=
  funext fun t => by simp [framedFlow, hx, hφ t]

/-- The index of a cover depends on the structure only on the orbit. -/
theorem HasOrbitIndex.congr_structure {ψ : (x : M) → TangentSpace (𝓡 3) x} {C : Set M} {k : ℕ}
    {n : ℤ} (h : HasOrbitIndex α J ψ C k n) (hJ : ∀ y ∈ C, J y = J' y)
    (hflow : ∀ φ, Manifold3.IsReebFlow α φ → ∀ y ∈ C, ∀ t, φ t y ∈ C) :
    HasOrbitIndex α J' ψ C k n := by
  obtain ⟨hk, hψ, hpos, hc, hc', φ, γ, T, hφ, hγ, hC, hne, hn⟩ := h
  have h0 : γ 0 ∈ C := hC ▸ mem_range_self 0
  have e : framedFlow α J ψ φ (γ 0) = framedFlow α J' ψ φ (γ 0) :=
    framedFlow_congr (hJ _ h0) fun t => hJ _ (hflow φ hφ _ h0 t)
  refine ⟨hk, hψ, fun y hy => hJ y hy ▸ hpos y hy, hc,
    hc'.congr fun y hy => by simp [hJ y hy], φ, γ, T, hφ, hγ, hC, fun w hw => hne w (e ▸ hw),
    e ▸ hn⟩

/-- **The index depends on the structure only at the current and at its orbits.** -/
theorem HasECHIndex.congr_structure {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {I : ℤ}
    (h : HasECHIndex α J p m 𝒞 I) (hJ' : IsCompatibleStructure α J')
    (hcur : ∀ S ∈ 𝒞.support, ∀ q ∈ S, J q.2 = J' q.2)
    (horb : ∀ C ∈ p.support ∪ m.support, ∀ y ∈ C, J y = J' y)
    (hflow : ∀ C ∈ p.support ∪ m.support, ∀ φ, Manifold3.IsReebFlow α φ → ∀ y ∈ C, ∀ t,
      φ t y ∈ C) :
    HasECHIndex α J' p m 𝒞 I := by
  obtain ⟨-, ψ, hψ, hker, v, ⟨hcv, him, hends⟩, d, q, n, hd, hq, hn, hI⟩ := h
  exact ⟨hJ', ψ, hψ, hker, v,
    ⟨fun S => (hcv S).congr_structure fun r hr => hcur S S.2 r (him S ▸ hr), him, hends⟩,
    d, q, n, hd, hq,
    fun C hC k hk => (hn C hC k hk).congr_structure (horb C hC) (hflow C hC), hI⟩

end EmbeddedContact

end
