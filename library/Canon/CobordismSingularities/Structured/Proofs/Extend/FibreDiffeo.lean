import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Feet
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SubmanifoldFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Connected.Clopen

/-!
# Fibrewise immersions and diffeomorphisms of families of submanifolds

A map between fibrewise submanifolds of the same dimension whose derivatives are injective on
the tangent spaces has local inverses smooth along fibres. If both families are compact, the
parameters at which it is a bijection of the members form an open and closed set. So a smooth
homotopy through immersions of closed submanifolds which starts at a bijection consists of
bijections.

## Main results

* `CobordismSingularities.Extend.exists_local_inverse`
* `CobordismSingularities.Extend.isClopen_bijOn`
* `CobordismSingularities.Extend.bijOn_of_homotopy`
-/

open Set Filter Canon Canon.Bordism
open scoped ContDiff Topology Manifold

namespace CobordismSingularities.Extend

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] {P : Type*} [TopologicalSpace P] {d : ℕ}
  {S : Set (E × P)}

/-- Every subspace is the image of a continuous projection. -/
theorem exists_projection (T : Submodule ℝ E) : ∃ π : E →L[ℝ] T, ∀ x : T, π x = x := by
  obtain ⟨π, hπ⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  exact ⟨LinearMap.toContinuousLinearMap π, LinearMap.congr_fun hπ⟩

/-- A point of a fibrewise submanifold has nearby points over all nearby parameters. -/
theorem eventually_exists_mem (hS : IsFibrewiseSubmanifold d S) {p : E × P} (hp : p ∈ S)
    {N : Set (E × P)} (hN : N ∈ 𝓝 p) : ∀ᶠ v in 𝓝 p.2, ∃ e, (e, v) ∈ S ∩ N := by
  obtain ⟨π, hπ⟩ :=
    exists_projection (Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1))
  obtain ⟨O, W, σ, hO, -, hpW, hσ, hval, huniq⟩ := hS.exists_graph hp rfl π hπ
  obtain ⟨hpO, hpσ⟩ := huniq p hpW hp
  have hpair : Continuous fun v : P ↦ (π p.1, v) := Continuous.prodMk_right _
  have hc : ContinuousAt (fun v ↦ (σ (π p.1, v), v)) p.2 :=
    (ContinuousAt.comp (x := p.2) (hσ.continuousOn.continuousAt (hO.mem_nhds hpO))
      hpair.continuousAt).prodMk continuousAt_id
  have hN' : ∀ᶠ v in 𝓝 p.2, (σ (π p.1, v), v) ∈ N := hc.eventually_mem (by simpa [hpσ] using hN)
  filter_upwards [(hO.preimage hpair).mem_nhds hpO, hN'] with v hv hvN
  exact ⟨_, (hval _ hv).1, hvN⟩

variable [FiniteDimensional ℝ F] {S' : Set (F × P)} {U : Set (E × P)} {h : E × P → F}

/-- **Local inverses.** A map of a fibrewise submanifold into another of the same dimension whose
derivatives are injective on the tangent spaces has local inverses smooth along fibres. -/
theorem exists_local_inverse (hS : IsFibrewiseSubmanifold d S)
    (hS' : IsFibrewiseSubmanifold d S') (hU : IsOpen U) (hh : IsSmoothAlongFibres h U)
    (hSU : S ⊆ U) (hmap : ∀ z ∈ S, (h z, z.2) ∈ S') {z₀ : E × P} (hz₀ : z₀ ∈ S)
    (hinj : InjOn (fibreDeriv h z₀)
      (Submodule.span ℝ (tangentConeAt ℝ {e | (e, z₀.2) ∈ S} z₀.1))) :
    ∃ (N : Set (E × P)) (N' : Set (F × P)) (g : F × P → E), IsOpen N ∧ IsOpen N' ∧ z₀ ∈ N ∧
      IsSmoothAlongFibres g N' ∧ (∀ y ∈ N', (g y, y.2) ∈ S ∩ N) ∧
      (∀ y ∈ S' ∩ N', h (g y, y.2) = y.1) ∧
      ∀ z ∈ S ∩ N, (h z, z.2) ∈ N' ∧ g (h z, z.2) = z.1 := by
  set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, z₀.2) ∈ S} z₀.1) with hT
  set T' := Submodule.span ℝ (tangentConeAt ℝ {e | (e, z₀.2) ∈ S'} (h z₀)) with hT'
  obtain ⟨π, hπ⟩ := exists_projection T
  obtain ⟨π', hπ'⟩ := exists_projection T'
  obtain ⟨O, W, σ, hO, hW, hzW, hσ, hval, huniq⟩ := hS.exists_graph hz₀ hT π hπ
  obtain ⟨O', W', σ', -, hW', hyW, -, -, huniq'⟩ :=
    hS'.exists_graph (p := (h z₀, z₀.2)) (hmap z₀ hz₀) hT' π' hπ'
  obtain ⟨hzO, hzσ⟩ := huniq z₀ hzW hz₀
  -- the map in the coordinates of the graphs
  have hmU : MapsTo (fun x : T × P ↦ (σ x, x.2)) O U := fun x hx ↦ hSU (hval x hx).1
  have hc : ContinuousOn (fun x : T × P ↦ (σ x, x.2)) O :=
    hσ.continuousOn.prodMk continuous_snd.continuousOn
  have hhσ : IsSmoothAlongFibres (fun x : T × P ↦ h (σ x, x.2)) O := hh.comp hσ hO hU hmU
  let O₂ := (O ∩ (fun x : T × P ↦ (σ x, x.2)) ⁻¹' W) ∩
    (O ∩ (fun x : T × P ↦ (h (σ x, x.2), x.2)) ⁻¹' W')
  have hO₂ : IsOpen O₂ := (hc.isOpen_inter_preimage hO hW).inter
    ((hhσ.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage hO hW')
  let f : T × P → T' := fun x ↦ π' (h (σ x, x.2))
  have hf : IsSmoothAlongFibres f O₂ := (hhσ.mono fun x hx ↦ hx.1.1).comp_left π'
  set x₀ : T × P := (π z₀.1, z₀.2)
  have hσx₀ : (σ x₀, x₀.2) = z₀ := Prod.ext hzσ rfl
  have hx₀ : x₀ ∈ O₂ := ⟨⟨hzO, by rw [mem_preimage, hσx₀]; exact hzW⟩, hzO, by
    rw [mem_preimage, hσx₀]; exact hyW⟩
  -- its derivative
  have hdσ : HasFDerivAt (fun t ↦ σ (t, z₀.2)) (fibreDeriv σ x₀) x₀.1 := hσ.hasFDerivAt hzO
  have hdh : HasFDerivAt (fun e ↦ h (e, z₀.2)) (fibreDeriv h z₀) (σ (x₀.1, z₀.2)) := by
    rw [show σ (x₀.1, z₀.2) = z₀.1 from hzσ]
    exact hh.hasFDerivAt (hSU hz₀)
  have hdf : fibreDeriv f x₀ = π'.comp ((fibreDeriv h z₀).comp (fibreDeriv σ x₀)) :=
    (π'.hasFDerivAt.comp x₀.1
      (HasFDerivAt.comp (g := fun e ↦ h (e, z₀.2)) x₀.1 hdh hdσ)).fderiv
  have hslice : ∀ᶠ t in 𝓝 x₀.1, (t, z₀.2) ∈ O :=
    (hO.preimage (Continuous.prodMk_left z₀.2)).mem_nhds hzO
  have hdinj : Function.Injective (fibreDeriv f x₀) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    have h1 : fibreDeriv σ x₀ u ∈ T := by
      have := StrataSmoothing.mem_span_tangentConeAt_of_map (M := {e | (e, z₀.2) ∈ S}) hdσ
        (hslice.mono fun t ht ↦ (hval _ ht).1) u
      rwa [show σ (x₀.1, z₀.2) = z₀.1 from hzσ] at this
    have h2 : fibreDeriv h z₀ (fibreDeriv σ x₀ u) ∈ T' := by
      have := StrataSmoothing.mem_span_tangentConeAt_of_map (M := {e | (e, z₀.2) ∈ S'})
        (HasFDerivAt.comp (g := fun e ↦ h (e, z₀.2)) x₀.1 hdh hdσ)
        (hslice.mono fun t ht ↦ hmap _ (hval _ ht).1) u
      rwa [show ((fun e ↦ h (e, z₀.2)) ∘ fun t ↦ σ (t, z₀.2)) x₀.1 = h z₀ from by
        show h (σ x₀, x₀.2) = _; rw [hσx₀]] at this
    have h3 : fibreDeriv h z₀ (fibreDeriv σ x₀ u) = 0 := by
      rw [hdf] at hu
      exact congrArg Subtype.val ((hπ' ⟨_, h2⟩).symm.trans hu)
    have h4 := hinj h1 (Submodule.zero_mem _) (h3.trans (map_zero _).symm)
    have h5 := hσ.fibreDeriv_section hO π (ι := ContinuousLinearMap.id ℝ T)
      (fun y hy ↦ (hval y hy).2) hzO u
    rw [h4, map_zero] at h5
    exact h5.symm
  have hdim : Module.finrank ℝ T = Module.finrank ℝ T' :=
    (hS.finrank_span_tangentConeAt hz₀).trans
      (hS'.finrank_span_tangentConeAt (p := (h z₀, z₀.2)) (hmap z₀ hz₀)).symm
  obtain ⟨G, hxG, hGO, hG, hGi⟩ := hf.exists_openPartialHomeomorph hO₂ hx₀
    (LinearMap.linearEquivOfInjective (fibreDeriv f x₀).toLinearMap hdinj
      hdim).toContinuousLinearEquiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  -- the inverse
  let q : E × P → T × P := fun z ↦ (π z.1, z.2)
  let q' : F × P → T' × P := fun y ↦ (π' y.1, y.2)
  have hqc : Continuous q := (π.continuous.comp continuous_fst).prodMk continuous_snd
  have hq'c : Continuous q' := (π'.continuous.comp continuous_fst).prodMk continuous_snd
  let N' := q' ⁻¹' G.target ∩ W'
  have hN' : IsOpen N' := (G.open_target.preimage hq'c).inter hW'
  have hGsymm : ∀ y ∈ N', (G.symm (q' y)).2 = y.2 ∧ f (G.symm (q' y)) = π' y.1 := fun y hy ↦ by
    have e := (hG _ (G.map_target hy.1)).symm.trans (G.right_inv hy.1)
    exact ⟨congrArg (fun x : T' × P ↦ x.2) e, congrArg Prod.fst e⟩
  let g : F × P → E := fun y ↦ σ ((G.symm (q' y)).1, y.2)
  have hsymm : ∀ y ∈ N', ((G.symm (q' y)).1, y.2) = G.symm (q' y) :=
    fun y hy ↦ Prod.ext rfl (hGsymm y hy).1.symm
  have hgO : ∀ y ∈ N', ((G.symm (q' y)).1, y.2) ∈ O₂ := fun y hy ↦ by
    rw [hsymm y hy]
    exact hGO (G.map_target hy.1)
  refine ⟨W ∩ q ⁻¹' G.source, N', g, hW.inter (G.open_source.preimage hqc), hN', ⟨hzW, hxG⟩,
    ?_, fun y hy ↦ ⟨(hval _ (hgO y hy).1.1).1, (hgO y hy).1.2, ?_⟩, fun y hy ↦ ?_,
    fun z hz ↦ ?_⟩
  · exact hσ.comp (hGi.comp (IsSmoothAlongFibres.of_contDiff (P := P) (U := N') π'.contDiff)
      hN' G.open_target fun y hy ↦ hy.1) hN' hO fun y hy ↦ (hgO y hy).1.1
  · show q (g y, y.2) ∈ G.source
    rw [show q (g y, y.2) = G.symm (q' y) from
      Prod.ext (hval _ (hgO y hy).1.1).2 (hGsymm y hy).1.symm]
    exact G.map_target hy.1
  · have hfy : π' (h (g y, y.2)) = π' y.1 := by
      have := (hGsymm y hy.2).2
      rwa [← hsymm y hy.2] at this
    have h1 := huniq' (h (g y, y.2), y.2) (hgO y hy.2).2.2 (hmap _ (hval _ (hgO y hy.2).1.1).1)
    have h2 := huniq' y hy.2.2 hy.1
    exact h1.2.symm.trans ((congrArg (fun a ↦ σ' (a, y.2)) hfy).trans h2.2)
  · obtain ⟨hzS, hzW, hzq⟩ := hz
    have hσq : σ (q z) = z.1 := (huniq z hzW hzS).2
    have hσq' : (σ (q z), (q z).2) = z := Prod.ext hσq rfl
    have hG' : G (q z) = q' (h z, z.2) := by
      rw [hG _ hzq]
      show (π' (h (σ (q z), (q z).2)), z.2) = _
      rw [hσq']
    have hzN : (h z, z.2) ∈ N' := ⟨by
      show q' (h z, z.2) ∈ G.target
      rw [← hG']
      exact G.map_source hzq, by
      have := (hGO hzq).2.2
      rw [mem_preimage, hσq'] at this
      exact this⟩
    refine ⟨hzN, ?_⟩
    show σ ((G.symm (q' (h z, z.2))).1, z.2) = z.1
    rw [← hG', G.left_inv hzq]
    exact hσq

variable [T2Space P]

/-- **Bijectivity of immersions is open and closed.** For a map of compact fibrewise submanifolds
of the same dimension, immersive on the members, the parameters over which it is a bijection
form an open and closed set. -/
theorem isClopen_bijOn (hS : IsFibrewiseSubmanifold d S) (hS' : IsFibrewiseSubmanifold d S')
    (hSc : IsCompact S) (hS'c : IsCompact S') (hU : IsOpen U) (hh : IsSmoothAlongFibres h U)
    (hSU : S ⊆ U) (hmap : ∀ z ∈ S, (h z, z.2) ∈ S')
    (hinj : ∀ z ∈ S, InjOn (fibreDeriv h z)
      (Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2) ∈ S} z.1))) :
    IsClopen {v | BijOn (fun e ↦ h (e, v)) {e | (e, v) ∈ S} {y | (y, v) ∈ S'}} := by
  choose! N N' g hN hN' hzN hg hgS hgh hgz using fun z (hz : z ∈ S) ↦
    exists_local_inverse hS hS' hU hh hSU hmap hz (hinj z hz)
  let Φ : E × P → F × P := fun z ↦ (h z, z.2)
  have hΦ : ContinuousOn Φ S := (hh.continuousOn.mono hSU).prodMk continuous_snd.continuousOn
  have himg : IsCompact (Φ '' S) := hSc.image_of_continuousOn hΦ
  have himg' : Φ '' S = S' ∩ ⋃ z ∈ S, N' z := by
    refine Subset.antisymm ?_ fun y ⟨hy, hy'⟩ ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hmap z hz, mem_biUnion hz (hgz z hz z ⟨hz, hzN z hz⟩).1⟩
    · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy'
      exact ⟨(g z y, y.2), (hgS z hz y hyz).1, Prod.ext (hgh z hz y ⟨hy, hyz⟩) rfl⟩
  -- the parameters over which it is onto
  let A : Set P := Prod.snd '' (S' \ Φ '' S)
  have hA : IsClosed A := by
    have : S' \ Φ '' S = S' \ ⋃ z ∈ S, N' z := by rw [himg', sdiff_self_inter]
    exact ((this ▸ hS'c.diff (isOpen_biUnion hN')).image continuous_snd).isClosed
  have hA' : IsOpen A := isOpen_iff_mem_nhds.2 fun v ⟨y, hy, hyv⟩ ↦ by
    subst hyv
    refine (eventually_exists_mem hS' hy.1 (himg.isClosed.isOpen_compl.mem_nhds hy.2)).mono ?_
    exact fun v ⟨e, he, he'⟩ ↦ ⟨(e, v), ⟨he, he'⟩, rfl⟩
  -- the parameters over which two points have the same image
  let Q : Set ((E × P) × (E × P)) := {w | w ∈ S ×ˢ S ∧ Φ w.1 = Φ w.2 ∧ w.1 ≠ w.2}
  have hQ : IsCompact Q := by
    have hΦ₂ : ContinuousOn (fun w : (E × P) × (E × P) ↦ (Φ w.1, Φ w.2)) (S ×ˢ S) :=
      hΦ.prodMap hΦ
    have hQ' : Q = ((S ×ˢ S) ∩ (fun w : (E × P) × (E × P) ↦ (Φ w.1, Φ w.2)) ⁻¹'
        diagonal (F × P)) \ ⋃ z ∈ S, N z ×ˢ N z := by
      ext ⟨z, z'⟩
      simp only [Q, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_diagonal_iff, Set.mem_sdiff,
        mem_iUnion, mem_prod, and_assoc, exists_prop]
      refine and_congr_right fun hz ↦ and_congr_right fun hz' ↦ and_congr_right fun he ↦
        ⟨fun hne ⟨u, hu, h1, h2⟩ ↦ hne ?_, fun hne heq ↦ hne ⟨z, hz, hzN z hz, heq ▸ hzN z hz⟩⟩
      have e1 := (hgz u hu z ⟨hz, h1⟩).2
      have e2 := (hgz u hu z' ⟨hz', h2⟩).2
      rw [show (h z, z.2) = (h z', z'.2) from he] at e1
      exact Prod.ext (e1.symm.trans e2) (show (Φ z).2 = (Φ z').2 by rw [he])
    rw [hQ']
    exact ((hSc.prod hSc).of_isClosed_subset (hΦ₂.preimage_isClosed_of_isClosed
      (hSc.prod hSc).isClosed isClosed_diagonal) inter_subset_left).diff
      (isOpen_biUnion fun z hz ↦ (hN z hz).prod (hN z hz))
  let B : Set P := (fun w : (E × P) × (E × P) ↦ w.1.2) '' Q
  have hB : IsClosed B := (hQ.image continuous_fst.snd).isClosed
  have hB' : IsOpen B := isOpen_iff_mem_nhds.2 fun v ⟨w, ⟨hw, he, hne⟩, hwv⟩ ↦ by
    subst hwv
    obtain ⟨⟨z, z'⟩, rfl⟩ : ∃ x, x = w := ⟨_, rfl⟩
    obtain ⟨C, C', hC, hC', hzC, hzC', hdisj⟩ := t2_separation hne
    have hy := hgz z hw.1 z ⟨hw.1, hzN z hw.1⟩
    have hy' := hgz z' hw.2 z' ⟨hw.2, hzN z' hw.2⟩
    have he' : (h z, z.2) = (h z', z'.2) := he
    have hc : ∀ u ∈ S, ∀ (D : Set (E × P)), IsOpen D → u ∈ D →
        ∀ᶠ y in 𝓝 (h u, u.2), (g u y, y.2) ∈ D := fun u hu D hD huD ↦ by
      have hu' := hgz u hu u ⟨hu, hzN u hu⟩
      refine (((hg u hu).continuousOn.continuousAt ((hN' u hu).mem_nhds hu'.1)).prodMk
        continuousAt_snd).eventually_mem (hD.mem_nhds ?_)
      show (g u (h u, u.2), u.2) ∈ D
      rw [hu'.2]
      exact huD
    have hev : ∀ᶠ y in 𝓝 (h z, z.2), y ∈ N' z ∧ y ∈ N' z' ∧
        (g z y, y.2) ∈ C ∧ (g z' y, y.2) ∈ C' := by
      refine ((hN' z hw.1).eventually_mem hy.1).and ((?_ : ∀ᶠ y in 𝓝 (h z, z.2), y ∈ N' z').and
        ((hc z hw.1 C hC hzC).and ?_))
      · rw [he']
        exact (hN' z' hw.2).eventually_mem hy'.1
      · rw [he']
        exact hc z' hw.2 C' hC' hzC'
    refine (eventually_exists_mem hS' (hmap z hw.1) hev).mono fun v ⟨e, heS, h1, h2, h3, h4⟩ ↦ ?_
    refine ⟨((g z (e, v), v), (g z' (e, v), v)), ⟨⟨(hgS z hw.1 _ h1).1, (hgS z' hw.2 _ h2).1⟩,
      Prod.ext ((hgh z hw.1 _ ⟨heS, h1⟩).trans (hgh z' hw.2 _ ⟨heS, h2⟩).symm) rfl,
      fun heq ↦ hdisj.le_bot ⟨h3, (congrArg (· ∈ C') heq).mpr h4⟩⟩, rfl⟩
  have hset : {v | BijOn (fun e ↦ h (e, v)) {e | (e, v) ∈ S} {y | (y, v) ∈ S'}} = (A ∪ B)ᶜ := by
    ext v
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or]
    refine ⟨fun hb ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ hmap _ he, fun a ha b hb hab ↦ ?_,
      fun y hy ↦ ?_⟩⟩
    · rintro ⟨⟨y, v⟩, ⟨hy, hy'⟩, rfl⟩
      obtain ⟨e, he, hey⟩ := hb.surjOn hy
      exact hy' ⟨(e, v), he, Prod.ext hey rfl⟩
    · rintro ⟨⟨⟨a, v⟩, ⟨b, v'⟩⟩, ⟨⟨ha, hb'⟩, he, hne⟩, rfl⟩
      obtain rfl : v = v' := congrArg Prod.snd he
      exact hne (Prod.ext (hb.injOn ha hb' (congrArg Prod.fst he)) rfl)
    · by_contra hne
      exact h2 ⟨((a, v), (b, v)), ⟨⟨ha, hb⟩, Prod.ext hab rfl,
        fun e ↦ hne (congrArg Prod.fst e)⟩, rfl⟩
    · by_contra hy'
      exact h1 ⟨(y, v), ⟨hy, fun ⟨z, hz, hzy⟩ ↦ hy' ⟨z.1, by
        obtain rfl : z.2 = v := congrArg Prod.snd hzy
        exact ⟨hz, congrArg Prod.fst hzy⟩⟩⟩, rfl⟩
  rw [hset]
  exact (IsClopen.union ⟨hA, hA'⟩ ⟨hB, hB'⟩).compl

/-- Over a connected space of parameters a bijection over one parameter gives one over all. -/
theorem bijOn_of_bijOn [PreconnectedSpace P] (hS : IsFibrewiseSubmanifold d S)
    (hS' : IsFibrewiseSubmanifold d S') (hSc : IsCompact S) (hS'c : IsCompact S') (hU : IsOpen U)
    (hh : IsSmoothAlongFibres h U) (hSU : S ⊆ U) (hmap : ∀ z ∈ S, (h z, z.2) ∈ S')
    (hinj : ∀ z ∈ S, InjOn (fibreDeriv h z)
      (Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2) ∈ S} z.1))) {v₀ : P}
    (h₀ : BijOn (fun e ↦ h (e, v₀)) {e | (e, v₀) ∈ S} {y | (y, v₀) ∈ S'}) (v : P) :
    BijOn (fun e ↦ h (e, v)) {e | (e, v) ∈ S} {y | (y, v) ∈ S'} := by
  exact Set.eq_univ_iff_forall.1
    ((isClopen_bijOn hS hS' hSc hS'c hU hh hSU hmap hinj).eq_univ ⟨v₀, h₀⟩) v

omit [T2Space P]

variable {W : Set E} {M : Set F}

/-- **A homotopy through immersions of closed submanifolds of the same dimension which starts at
a bijection consists of bijections.** -/
theorem bijOn_of_homotopy (hW : IsSubmanifold d W) (hM : IsSubmanifold d M) (hWc : IsCompact W)
    (hMc : IsCompact M) {h : E × ℝ → F} {U : Set (E × ℝ)} (hU : IsOpen U)
    (hWU : W ×ˢ Icc (0 : ℝ) 1 ⊆ U) (hh : ContDiffOn ℝ ∞ h U)
    (hmap : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, h (x, t) ∈ M)
    (hinj : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fderiv ℝ (fun e ↦ h (e, t)) x)
      (Submodule.span ℝ (tangentConeAt ℝ W x)))
    (h₀ : BijOn (fun e ↦ h (e, 0)) W M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    BijOn (fun e ↦ h (e, t)) W M := by
  have hfst : ∀ {G : Type} [TopologicalSpace G] {K : Set G}, IsCompact K →
      IsCompact {q : G × Icc (0 : ℝ) 1 | q.1 ∈ K} := fun {G} _ {K} hK ↦ by
    convert hK.prod (isCompact_univ (X := Icc (0 : ℝ) 1)) using 1
    ext q; simp
  exact bijOn_of_bijOn (h := fun q : E × Icc (0 : ℝ) 1 ↦ h (q.1, q.2))
    (hW.isFibrewiseSubmanifold (P := Icc (0 : ℝ) 1)) hM.isFibrewiseSubmanifold (hfst hWc)
    (hfst hMc) (hU.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    ((IsSmoothAlongFibres.of_contDiffOn_prod hU hh).pullback continuous_subtype_val)
    (fun q hq ↦ hWU ⟨hq, q.2.2⟩) (fun q hq ↦ hmap _ hq _ q.2.2)
    (fun q hq ↦ hinj _ hq _ q.2.2) (v₀ := ⟨0, left_mem_Icc.2 zero_le_one⟩) h₀ ⟨t, ht⟩

end CobordismSingularities.Extend
