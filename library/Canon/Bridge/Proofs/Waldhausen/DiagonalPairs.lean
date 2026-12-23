/-
Splittings of the three-sphere with diagonal systems of one genus.
-/
import Canon.Bridge.Proofs.Waldhausen.BandCircle
import Canon.Bridge.Proofs.Waldhausen.SurfaceGenus
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OddFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Compare
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.NeutralNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.PathClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Systems
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SphereSideExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Systems

/-!
# Diagonal systems determine a splitting of the three-sphere

Two splittings of the three-sphere with diagonal systems of equally many pairs are carried onto
one another by a diffeomorphism.

Route: the cores null in either side are maximal cut systems of the surface, the two systems
dual to one another. A diffeomorphism of the surfaces carries the second systems onto one another,
and a word of twists that keeps them carries the first system onto one joined to the other first
system by a neutral step, whose curves therefore still bound discs in the side. So the
diffeomorphism of the surfaces extends over the two sides.

## Main results

* `WaldhausenSphere.exists_diffeomorph_of_diagonalSystem`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

open Canon Canon.Chartwise

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {h : SphereThree → ℝ} {o : ManifoldOrientation (𝓡 3) SphereThree}

/-- The zero level and collar of a splitting, as a collar of the negative side. -/
private theorem isSideCollar_collar (hh : Continuous h) (m : LevelModel o h) :
    IsSideCollar m.collar {x | h x < 0} ∧
      closure {x | h x < 0} = {x | h x ≤ 0} ∧
      closure (closure {x | h x < 0})ᶜ = {x | 0 ≤ h x} := by
  have hneg : ∀ p t, h (m.collar (p, t)) < 0 ↔ t < 0 := fun p t => by
    rw [← not_le, le_iff_lt_or_eq, m.pos_iff, eq_comm, m.zero_iff, eq_comm, ← le_iff_lt_or_eq,
      not_le]
  have hzero : ∀ p, m.collar (p, 0) ∈ closure {x | h x < 0} := fun p => by
    have hc : Continuous fun t : ℝ => m.collar (p, t) :=
      m.isOpenEmbedding.continuous.comp (Continuous.prodMk_right p)
    have hsub : (fun t : ℝ => m.collar (p, t)) '' Iio 0 ⊆ {x | h x < 0} := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hneg p t).2 ht
    refine closure_mono hsub (image_closure_subset_closure_image hc ⟨0, ?_, rfl⟩)
    rw [closure_Iio]
    exact self_mem_Iic
  have hfr : frontier {x | h x < 0} = m.collar '' (univ ×ˢ {0}) := by
    rw [(isOpen_lt hh continuous_const).frontier_eq]
    refine subset_antisymm (fun x hx => ?_) ?_
    · have h0 : h x = 0 := le_antisymm
        (closure_lt_subset_le hh continuous_const hx.1) (not_lt.1 hx.2)
      obtain ⟨p, rfl⟩ := m.range_zero.ge h0
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro _ ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact ⟨hzero p, fun hlt => lt_irrefl (0 : ℝ) ((hneg p 0).1 hlt)⟩
  have hS : IsSideCollar m.collar {x | h x < 0} :=
    ⟨m.isLocalDiffeomorph, m.injective, hneg, isOpen_lt hh continuous_const, hfr⟩
  refine ⟨hS, subset_antisymm (closure_lt_subset_le hh continuous_const) fun x hx => ?_, ?_⟩
  · rcases (show h x ≤ 0 from hx).lt_or_eq with h1 | h1
    · exact subset_closure h1
    · obtain ⟨p, rfl⟩ := m.range_zero.ge h1
      exact hzero p
  · have hcc : closure (closure {x | h x < 0})ᶜ = {x | h x < 0}ᶜ :=
      IsSideCollar.closure_compl_closure (N := orientedSphereThree) hS
    rw [hcc]
    ext x
    simp

/-- The surface of a splitting with a genus is connected and has the Euler characteristic of
that genus. -/
private theorem surface_spec {g : ℕ} (hg : HasGenus h g) (m : LevelModel o h) :
    ConnectedSpace m.surface.carrier ∧ HasEulerChar m.surface.carrier (2 - 2 * (g : ℤ)) := by
  have : ConnectedSpace {x | h x = 0} := hg.isSurfaceOfType.connectedSpace
  exact ⟨m.zeroHomeomorph.symm.surjective.connectedSpace m.zeroHomeomorph.symm.continuous,
    hg.hasEulerChar.of_homeomorph m.zeroHomeomorph.symm⟩

/-- The core of a band lies in the frontier of the negative side. -/
private theorem range_circleCurve_subset {m : LevelModel o h}
    (hC : IsSideCollar m.collar {x | h x < 0}) (c : Band h) :
    c.circleCurve.range ⊆ frontier {x | h x < 0} := by
  rw [c.range_circleCurve, hC.frontier_eq]
  refine c.core_subset.trans fun x hx => ?_
  obtain ⟨p, rfl⟩ := m.range_zero.ge hx
  exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩

/-- The cores of a diagonal system as two maximal cut systems dual to one another, with discs in
the two closed sides. -/
private theorem exists_systems {g : ℕ} (hh : Continuous h) (m : LevelModel o h) (hg : HasGenus h g)
    (D : DiagonalSystem h g) :
    ∃ va vb : CutVertex g m.surface.carrier,
      (∀ i, (va.curve i).MeetsOnce (vb.curve i)) ∧
      (∀ i j, i ≠ j → Disjoint (va.curve i).range (vb.curve j).range) ∧
      (∀ i, ∃ F : ℂ → SphereThree, ContinuousOn F (closedBall 0 1) ∧
        (∀ z ∈ closedBall 0 1, F z ∈ closure (closure {x | h x < 0})ᶜ) ∧
        ∀ t : ℝ, F (Complex.exp (2 * π * Complex.I * t)) = m.collar (va.curve i t, 0)) ∧
      ∀ i, ∃ F : ℂ → SphereThree, ContinuousOn F (closedBall 0 1) ∧
        (∀ z ∈ closedBall 0 1, F z ∈ closure {x | h x < 0}) ∧
        ∀ t : ℝ, F (Complex.exp (2 * π * Complex.I * t)) = m.collar (vb.curve i t, 0) := by
  obtain ⟨hcon, hχ⟩ := surface_spec hg m
  obtain ⟨hC, hle, hge⟩ := isSideCollar_collar hh m
  choose x hx using fun i => hC.exists_curve _ (range_circleCurve_subset hC (D.a i))
  choose y hy using fun i => hC.exists_curve _ (range_circleCurve_subset hC (D.b i))
  have hinj : Injective fun p : m.surface.carrier => m.collar (p, (0 : ℝ)) :=
    fun p q e => congrArg Prod.fst (m.injective e)
  have himg : ∀ (c : Band h) (γ : SimpleClosedCurve (𝓡 2) m.surface.carrier),
      (∀ t, m.collar (γ t, 0) = c.circleCurve t) →
        (fun p => m.collar (p, 0)) '' γ.range = c.core := fun c γ hγ => by
    rw [← c.range_circleCurve, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hγ)
  have hdisj : ∀ (c d : Band h) (γ δ : SimpleClosedCurve (𝓡 2) m.surface.carrier),
      (∀ t, m.collar (γ t, 0) = c.circleCurve t) → (∀ t, m.collar (δ t, 0) = d.circleCurve t) →
        Disjoint c.core d.core → Disjoint γ.range δ.range := fun c d γ δ hγ hδ hcd =>
    (disjoint_image_iff hinj).1 (by rw [himg c γ hγ, himg d δ hδ]; exact hcd)
  have hmeet : ∀ i, (x i).MeetsOnce (y i) := fun i => by
    obtain ⟨z, w, hz, hw, hzw, hint, hli⟩ := D.crossesOnce i
    obtain ⟨s, rfl⟩ := Band.exists_turn_eq hz
    obtain ⟨t, rfl⟩ := Band.exists_turn_eq hw
    refine hC.meetsOnce (hx i) (hy i) (s := s) (t := t) hzw ?_ ?_
    · rw [Band.range_circleCurve, Band.range_circleCurve, hint]
      rfl
    · rw [Band.velocity_circleCurve, Band.velocity_circleCurve]
      have h2π : (2 * π : ℝ) ≠ 0 := by positivity
      convert hli.units_smul fun _ => Units.mk0 (2 * π : ℝ) h2π using 1
      funext k
      fin_cases k <;> simp [Units.smul_def]
  have hxd : Pairwise fun i j => Disjoint (x i).range (x j).range := fun i j hij =>
    hdisj _ _ _ _ (hx i) (hx j) (D.disjoint_a hij)
  have hyd : Pairwise fun i j => Disjoint (y i).range (y j).range := fun i j hij =>
    hdisj _ _ _ _ (hy i) (hy j) (D.disjoint_b hij)
  have hxy : ∀ i j, i ≠ j → Disjoint (x i).range (y j).range := fun i j hij =>
    hdisj _ _ _ _ (hx i) (hy j) (D.disjoint_ab i j hij)
  have hcut : ∀ {u v : Fin g → SimpleClosedCurve (𝓡 2) m.surface.carrier},
      (Pairwise fun i j => Disjoint (u i).range (u j).range) →
      (∀ i, (u i).MeetsOnce (v i)) → (∀ i j, i ≠ j → Disjoint (u i).range (v j).range) →
        IsCutSystem u := fun {u v} hu huv hd => by
    refine isCutSystem_of_triangular m.surface.orientation hu (fun _ => 0) (y := v)
      (fun i j _ => ?_) (fun i j _ => ?_) (fun j => by rw [(huv j).2]; exact odd_one)
      fun i j hij _ => by rw [(hd i j hij).inter_eq, ncard_empty]; exact Even.zero
    · rcases eq_or_ne i j with rfl | hij
      · exact (huv i).1
      · exact fun s t e => absurd e fun e =>
          disjoint_left.1 (hd i j hij) (mem_range_self s) ⟨t, e.symm⟩
    · rcases eq_or_ne i j with rfl | hij
      · exact finite_of_ncard_ne_zero (by rw [(huv i).2]; exact one_ne_zero)
      · rw [(hd i j hij).inter_eq]
        exact finite_empty
  have hxc : IsCutSystem x := hcut hxd hmeet hxy
  have hyc : IsCutSystem y := hcut hyd (fun i => (hmeet i).symm)
    fun i j hij => (hxy j i hij.symm).symm
  have hdisc : ∀ (c : Band h) (γ : SimpleClosedCurve (𝓡 2) m.surface.carrier) (A : Set SphereThree),
      (∀ t, m.collar (γ t, 0) = c.circleCurve t) → c.IsNullIn A →
      ∃ F : ℂ → SphereThree, ContinuousOn F (closedBall 0 1) ∧
        (∀ z ∈ closedBall 0 1, F z ∈ A) ∧
        ∀ t : ℝ, F (Complex.exp (2 * π * Complex.I * t)) = m.collar (γ t, 0) := by
    rintro c γ A hγ ⟨F, hF, hFA, hFc⟩
    refine ⟨F, hF, fun z hz => hFA hz, fun t => ?_⟩
    rw [hγ, c.circleCurve_apply]
    refine hFc (mem_sphere_zero_iff_norm.2 ?_)
    rw [show (2 * π * Complex.I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  exact ⟨⟨x, hxc, hxc.not_isPreconnected_compl_sdiff hχ⟩,
    ⟨y, hyc, hyc.not_isPreconnected_compl_sdiff hχ⟩, hmeet, hxy,
    fun i => hdisc (D.a i) _ _ (hx i) (hge ▸ D.isNullIn_a i),
    fun i => hdisc (D.b i) _ _ (hy i) (hle ▸ D.isNullIn_b i)⟩

/-- Discs on the images of the curves of a system, from discs on curves with the same points. -/
private theorem exists_disc_of_range_eq {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {f : F → SphereThree} {s : Set SphereThree}
    {γ δ : SimpleClosedCurve (𝓡 2) F} (hr : δ.range = γ.range)
    (hγ : ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = f (γ t)) :
    ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = f (δ t) :=
  let ⟨_, hD, hDs, hDt⟩ := hγ
  γ.exists_disc_of_mem_range hD hDs hDt δ.contMDiff_toFun.continuous δ.periodic
    fun t => hr ▸ mem_range_self t

/-- **Diagonal systems determine the splitting.**  Two splittings of the three-sphere with
diagonal systems of equally many pairs, on surfaces of that genus, are carried onto one another,
side to side, by a diffeomorphism. -/
theorem exists_diffeomorph_of_diagonalSystem {g : ℕ} {h k : SphereThree → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hhr : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hkr : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hgh : HasGenus h g) (hgk : HasGenus k g) (D : DiagonalSystem h g) (D' : DiagonalSystem k g) :
    ∃ Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      ∀ x, (0 < h x ↔ 0 < k (Φ x)) ∧ (h x = 0 ↔ k (Φ x) = 0) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let o : ManifoldOrientation (𝓡 3) SphereThree := ManifoldOrientation.sphere 3
  obtain ⟨m⟩ := nonempty_levelModel o hh hhr
  obtain ⟨m'⟩ := nonempty_levelModel o hk hkr
  obtain ⟨hS, -⟩ := surface_spec hgh m
  obtain ⟨hS', -⟩ := surface_spec hgk m'
  obtain ⟨hC, hle, hge⟩ := isSideCollar_collar hh.continuous m
  obtain ⟨hC', hle', hge'⟩ := isSideCollar_collar hk.continuous m'
  obtain ⟨va, vb, hmeet, hoff, hda, hdb⟩ := exists_systems hh.continuous m hgh D
  obtain ⟨va', vb', hmeet', hoff', hda', hdb'⟩ := exists_systems hk.continuous m' hgk D'
  -- the second systems onto one another
  obtain ⟨e, -, he⟩ := CutVertex.exists_diffeomorph_image_eq vb vb'
  have hxy : ∀ i, ((va.map e).curve i).MeetsOnce (vb'.curve i) := fun i =>
    (hmeet i).of_image e (va.range_map_curve e i) (he i).symm
  have hxd : ∀ i j, i ≠ j → Disjoint ((va.map e).curve i).range (vb'.curve j).range :=
    fun i j hij => by
      rw [va.range_map_curve, ← he j]
      exact disjoint_image_of_injective e.injective (hoff i j hij)
  -- the first systems onto ones joined by a neutral step
  obtain ⟨u, -, huy, hstep⟩ :=
    CutVertex.exists_dualWord m'.surface.orientation hxy hxd hmeet' hoff'
  set α : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m'.surface.carrier :=
    e.trans (TwistWord.toDiffeomorph u)
  have hcol' : Continuous fun p : m'.surface.carrier => m'.collar (p, (0 : ℝ)) :=
    m'.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hin' : ∀ p, m'.collar (p, (0 : ℝ)) ∈ closure (closure {x | k x < 0})ᶜ := fun p => by
    rw [hge']
    exact ((m'.zero_iff p 0).2 rfl).ge
  have hαa : ∀ i, ∃ F : ℂ → SphereThree, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, F z ∈ closure (closure {x | k x < 0})ᶜ) ∧
      ∀ t : ℝ, F (Complex.exp (2 * π * Complex.I * t)) = m'.collar (α (va.curve i t), 0) :=
    fun i => hstep.symm.exists_disc (f := fun p => m'.collar (p, (0 : ℝ))) hcol' hin' hda' i
  have hαb : ∀ i, ∃ F : ℂ → SphereThree, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, F z ∈ closure {x | k x < 0}) ∧
      ∀ t : ℝ, F (Complex.exp (2 * π * Complex.I * t)) = m'.collar (α (vb.curve i t), 0) :=
    fun i => exists_disc_of_range_eq (f := fun p => m'.collar (p, (0 : ℝ)))
      (δ := (vb.curve i).mapDiffeomorph α) (by
        rw [SimpleClosedCurve.range_mapDiffeomorph, show ⇑α = TwistWord.toDiffeomorph u ∘ e from
          rfl,
          image_comp, he, huy]) (hdb' i)
  -- the extensions over the two sides
  obtain ⟨Ψ₁, δ₁, hδ₁, hs₁, hi₁, hg₁⟩ := hC.exists_extension_sphere hC' α vb hdb hαb
  obtain ⟨Ψ₂, δ₂, hδ₂, hs₂, hi₂, hg₂⟩ := hC.turn.exists_extension_sphere hC'.turn α va
    (fun i => (hda i).imp fun _ hF => ⟨hF.1, hF.2.1, by simpa using hF.2.2⟩)
    (fun i => (hαa i).imp fun _ hF => ⟨hF.1, hF.2.1, by simpa using hF.2.2⟩)
  have hcc : closure (closure {x | h x < 0})ᶜ = {x | h x < 0}ᶜ :=
    IsSideCollar.closure_compl_closure (N := orientedSphereThree) hC
  have hcc' : closure (closure {x | k x < 0})ᶜ = {x | k x < 0}ᶜ :=
    IsSideCollar.closure_compl_closure (N := orientedSphereThree) hC'
  rw [hcc] at hs₂ hi₂
  rw [hcc'] at hi₂
  obtain ⟨Φ, hΦ₁, hΦ₂, -⟩ := hC.exists_diffeomorph_of_sides hC' α.bijective hs₁ hi₁ hs₂ hi₂
    (lt_min hδ₁ hδ₂) (fun p t ht => hg₁ p t (ht.trans_le (min_le_left _ _))) fun p t ht => by
      simpa using hg₂ p (-t) (by rw [abs_neg]; exact ht.trans_le (min_le_right _ _))
  have hle₀ : ∀ x, h x ≤ 0 ↔ k (Φ x) ≤ 0 := by
    have himg : Φ '' {x | h x ≤ 0} = {x | k x ≤ 0} := by
      rw [← hle, ← hle', ← hi₁]
      exact hΦ₁.image_eq
    intro x
    have hmem : Φ x ∈ Φ '' {x | h x ≤ 0} ↔ x ∈ {x | h x ≤ 0} := Φ.injective.mem_set_image
    rw [himg] at hmem
    exact hmem.symm
  have hge₀ : ∀ x, 0 ≤ h x ↔ 0 ≤ k (Φ x) := by
    have himg : Φ '' {x | 0 ≤ h x} = {x | 0 ≤ k x} := by
      rw [← hge, ← hge', hcc, hcc', ← hi₂]
      exact hΦ₂.image_eq
    intro x
    have hmem : Φ x ∈ Φ '' {x | 0 ≤ h x} ↔ x ∈ {x | 0 ≤ h x} := Φ.injective.mem_set_image
    rw [himg] at hmem
    exact hmem.symm
  exact ⟨Φ, fun x => ⟨by rw [← not_le, ← not_le, hle₀],
    by rw [le_antisymm_iff, le_antisymm_iff, hle₀, hge₀]⟩⟩

end WaldhausenSphere

end
