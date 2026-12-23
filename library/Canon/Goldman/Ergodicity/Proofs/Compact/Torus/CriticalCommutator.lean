/-
Lifted commutators against a maximal torus.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.AdjointQuotient
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Elliptic
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.ExceptionalValues
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SmallComplement

/-!
# Lifted commutators against a maximal torus

Let `P` cover the quotient of `G` by its centre with the lifted commutator `c` and the map `j` to
`G`, and let `t` be a maximal abelian subspace.  At a pair `(a, ex x)` with `Fix Ad (ex x) = t`
and only central vectors of `t` fixed by `a`, the map `(a, x) ↦ c a (ex x)` on `G × t` is open.
Its image is closed, and it contains every point over a value that is not exceptional: these
points form a dense connected set, as a small saturated neighbourhood in `G` less a set of
codimension two is connected and `P` is simply connected.

## Main results

* `Goldman.CompactErgodicity.isPreconnected_compl_preimage`: small saturated sets do not
  disconnect `P`.
* `Goldman.CompactErgodicity.image_mem_nhds_of_regular`: openness at regular pairs.
* `Goldman.CompactErgodicity.exists_smallValues`: a closed set of codimension two in the quotient
  with all exceptional values.
* `Goldman.CompactErgodicity.exists_regular_pair`: every point of `P` over no exceptional value
  is the lifted commutator of a regular pair.
-/

open Filter Function Set Module
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

open LieGroup LieGroup.ChartCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  (hφ : Continuous φ) (hinj : Injective φ) {ex : E → G}
  (hex : ∀ v, φ (ex v) = NormedSpace.exp (repDeriv φ v))
  (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1)

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
/-- The adjoint action of a central element is trivial. -/
theorem chartAd_eq_of_mem_center_group {k : G} (hk : k ∈ Subgroup.center G) :
    chartAd 𝓘(ℝ, E) k = chartAd 𝓘(ℝ, E) (1 : G) := by
  simp only [chartAd, ← Subgroup.mem_center_iff.1 hk _, mul_inv_cancel_right, one_mul, inv_one,
    mul_one]

include hφ hinj hex hexs hex0 in
/-- Near one the central elements are exponentials of central vectors. -/
theorem exists_nhds_one_mem_center :
    ∃ S ∈ 𝓝 (1 : G), ∀ g ∈ S, g ∈ Subgroup.center G →
      ∃ ζ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G, g = ex ζ := by
  have h := eventually_bracket_eq_zero_of_chartAd_expMap_eq (E := E) hφ hinj hex
  refine ⟨_, expMap_mul_image_mem_nhds hφ hinj hex hexs hex0 (V := ⊤) (C := ⊥)
    (sup_bot_eq (a := ⊤)) 1 (prod_mem_nhds ((continuous_subtype_val.tendsto' 0 0 rfl).eventually h)
      (univ_mem (f := 𝓝 (0 : (⊥ : Submodule ℝ E))))), ?_⟩
  rintro _ ⟨⟨v, u⟩, ⟨hv, -⟩, rfl⟩ hc
  have hu : (u : E) = 0 := (Submodule.mem_bot ℝ).1 u.2
  simp only [hu, hex0, mul_one, one_mul] at hc ⊢
  refine ⟨v, (mem_centerSubmodule 𝓘(ℝ, E)).2 fun a => ?_, rfl⟩
  rw [structureForm_swap, hv a (by rw [chartAd_eq_of_mem_center_group hc, chartAd_one]; rfl),
    neg_zero]

variable {P : Type*} [Group P] [TopologicalSpace P] {p : P →* G ⧸ Subgroup.center G} {j : P →* G}

include hφ hinj hex hexs hex0 in
/-- A set stable under the exponentials of central vectors stays small when the whole centre is
added: finitely many translates of these exponentials exhaust the centre. -/
theorem exists_cover_saturation {B : Set G}
    (hB : ∀ g ∈ B, ∀ ζ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G, g * ex ζ ∈ B) {k : ℕ} {ι : Type*}
    [Countable ι] {f : ι → EuclideanSpace ℝ (Fin k) → G} {D : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hfD : ∀ i, IsOpen (D i) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) 1 (f i) (D i))
    (hcov : B ⊆ ⋃ i, f i '' D i) :
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin k) → G) (D' : ℕ → Set (EuclideanSpace ℝ (Fin k))),
      (∀ i, IsOpen (D' i) ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) 1 (g i) (D' i)) ∧
      ((↑) : G → G ⧸ Subgroup.center G) ⁻¹' ((↑) '' B) ⊆ ⋃ i, g i '' D' i := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have : Nonempty G := ⟨1⟩
  obtain ⟨S, hS, hSc⟩ := exists_nhds_one_mem_center hφ hinj hex hexs hex0
  obtain ⟨T, hT, hTS⟩ := (isClosed_center G).isCompact.elim_nhds_subcover
    (fun w => (w⁻¹ * ·) ⁻¹' S) fun w _ =>
      ((continuous_const_mul w⁻¹).tendsto' w 1 (inv_mul_cancel w)) hS
  obtain ⟨g, D', hg, hsub⟩ := exists_nat_family (ι := ι × T)
    (p := fun (h : EuclideanSpace ℝ (Fin k) → G) R => IsOpen R ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) 1 h R)
    (fun _ => ⟨isOpen_empty, fun _ h => h.elim⟩) (f := fun i x => f i.1 x * (i.2 : G))
    (D := fun i => D i.1) fun i => ⟨(hfD i.1).1, (hfD i.1).2.mul contMDiffOn_const⟩
  refine ⟨g, D', hg, Subset.trans ?_ hsub⟩
  rintro x ⟨b, hb, hbx⟩
  obtain ⟨w, hw, hwS⟩ := mem_iUnion₂.1 (hTS (QuotientGroup.eq.1 hbx))
  obtain ⟨ζ, hζ, he⟩ := hSc _ hwS (mul_mem (inv_mem (hT w hw)) (QuotientGroup.eq.1 hbx))
  obtain ⟨i, y, hy, hfy⟩ := mem_iUnion.1 (hcov (hB b hb ζ hζ))
  refine mem_iUnion.2 ⟨(i, ⟨w, hw⟩), y, hy, ?_⟩
  simp only [hfy]
  rw [mul_assoc, Subgroup.mem_center_iff.1 (hT w hw) (ex ζ), ← he, mul_inv_cancel_left,
    mul_inv_cancel_left]

include hφ hinj hex hexs hex0 in
/-- **Saturated small sets in the cover.** If `B` is stable under the exponentials of central
vectors and covered by images of a space of codimension two, the points of `P` over the other
elements form a dense preconnected set. -/
theorem isPreconnected_compl_preimage [PreconnectedSpace P] (hp : IsCoveringMap p)
    (hjp : ∀ z, ((j z : G) : G ⧸ Subgroup.center G) = p z) {B : Set G}
    (hB : ∀ g ∈ B, ∀ ζ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G, g * ex ζ ∈ B) {k : ℕ}
    (hk : k + 1 < finrank ℝ E) {ι : Type*} [Countable ι] {f : ι → EuclideanSpace ℝ (Fin k) → G}
    {D : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hfD : ∀ i, IsOpen (D i) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) 1 (f i) (D i))
    (hcov : B ⊆ ⋃ i, f i '' D i) :
    IsPreconnected (j ⁻¹' B)ᶜ ∧ Dense (j ⁻¹' B)ᶜ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  obtain ⟨g, D', hg, hq⟩ := exists_cover_saturation hφ hinj hex hexs hex0 hB hfD hcov
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin k)) + 1 < finrank ℝ E := by
    rwa [finrank_euclideanSpace_fin]
  have hsub : (p ⁻¹' ((↑) '' B))ᶜ ⊆ (j ⁻¹' B)ᶜ :=
    compl_subset_compl.2 fun z hz => ⟨j z, hz, hjp z⟩
  have hdense := Orbit.dense_compl_preimage hp.isLocalHomeomorph QuotientGroup.isOpenQuotientMap_mk
    hdim (fun i => (hg i).1) (fun i => (hg i).2) hq
  have hconn := Orbit.isPreconnected_sdiff_preimage hp.isLocalHomeomorph
    QuotientGroup.isOpenQuotientMap_mk hdim (fun i => (hg i).1) (fun i => (hg i).2) hq isOpen_univ
    isPreconnected_univ
  rw [← compl_eq_univ_sdiff] at hconn
  exact ⟨hconn.subset_closure hsub (hdense.closure_eq ▸ subset_univ _), hdense.mono hsub⟩

include hφ hinj hex in
/-- The exceptional values are stable under the exponentials of central vectors. -/
theorem mul_expMap_mem_exceptionalValues {t : Submodule ℝ E} {g : G}
    (hg : g ∈ exceptionalValues t ex) {ζ : E} (hζ : ζ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G) :
    g * ex ζ ∈ exceptionalValues t ex := by
  have hz := (mem_centerSubmodule 𝓘(ℝ, E)).1 hζ
  rcases hg with ⟨η, hη, hηz, hfix⟩ | ⟨a, x, hx, hy, ζ', hζ', rfl⟩
  · refine .inl ⟨η, hη, hηz, ?_⟩
    rw [chartAd_mul, ContinuousLinearMap.comp_apply, chartAd_expMap_eq_self hφ hinj hex (by
      rw [structureForm_swap, hz, neg_zero]), hfix]
  · refine .inr ⟨a, x, hx, hy, ζ' + ζ, (Goldman.centerSubmodule 𝓘(ℝ, E) G).add_mem hζ' hζ, ?_⟩
    rw [expMap_add hφ hinj hex (hz ζ'), mul_assoc]

variable (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  {c : G → G → P}

omit [CompactSpace G] [T2Space G] in
include hB hsym hpos in
/-- The derivative of the commutator on `G × t`, with the centre added, is onto at a regular
pair. -/
theorem surjective_deriv_of_regular {a b : G} (hreg : ∀ y, chartAd 𝓘(ℝ, E) b y = y ↔ y ∈ t)
    (ha : ∀ η ∈ t, chartAd 𝓘(ℝ, E) a η = η → η ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G)
    (hfix : ∀ (k : G), ∀ ζ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G, chartAd 𝓘(ℝ, E) k ζ = ζ) (e : E) :
    ∃ (X : E) (Y : t) (ζ : Goldman.centerSubmodule 𝓘(ℝ, E) G),
      chartAd 𝓘(ℝ, E) (b * a * b⁻¹ * a⁻¹) X - chartAd 𝓘(ℝ, E) b X +
        (chartAd 𝓘(ℝ, E) (b * a) Y - chartAd 𝓘(ℝ, E) b Y) + ζ = e := by
  set z := Goldman.centerSubmodule 𝓘(ℝ, E) G
  have hAd : ∀ (a b : G) (x : E), chartAd 𝓘(ℝ, E) (a * b) x =
      chartAd 𝓘(ℝ, E) a (chartAd 𝓘(ℝ, E) b x) := fun a b x => by rw [chartAd_mul]; rfl
  have hadj : ∀ (k : G) u v, Bc (chartAd 𝓘(ℝ, E) k u) v = Bc u (chartAd 𝓘(ℝ, E) k⁻¹ v) :=
    fun k u v => by
      conv_lhs => rw [← chartAd_apply_inv 𝓘(ℝ, E) k v, hB]
  let F : E × t × z →L[ℝ] E :=
    (chartAd 𝓘(ℝ, E) (b * a * b⁻¹ * a⁻¹) - chartAd 𝓘(ℝ, E) b).comp
      (ContinuousLinearMap.fst ℝ E (t × z)) +
    ((chartAd 𝓘(ℝ, E) (b * a) - chartAd 𝓘(ℝ, E) b).comp t.subtypeL).comp
      ((ContinuousLinearMap.fst ℝ t z).comp (ContinuousLinearMap.snd ℝ E (t × z))) +
    z.subtypeL.comp ((ContinuousLinearMap.snd ℝ t z).comp (ContinuousLinearMap.snd ℝ E (t × z)))
  suffices h : LinearMap.range F.toLinearMap = ⊤ by
    obtain ⟨⟨X, Y, ζ⟩, he⟩ := LinearMap.range_eq_top.1 h e
    exact ⟨X, Y, ζ, by simpa [F] using he⟩
  by_contra hne
  set W := LinearMap.range F.toLinearMap
  let Ψ : E →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun κ => (Bc.flip κ).toLinearMap.comp W.subtype
      map_add' := fun u v => LinearMap.ext fun w => by simp
      map_smul' := fun r u => LinearMap.ext fun w => by simp }
  obtain ⟨κ, hκ, hκ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Ψ) (by
      rw [Subspace.dual_finrank_eq]; exact Submodule.finrank_lt hne))
  have horth : ∀ X (Y : t) (ζ : z), Bc (chartAd 𝓘(ℝ, E) (b * a * b⁻¹ * a⁻¹) X) κ -
      Bc (chartAd 𝓘(ℝ, E) b X) κ + (Bc (chartAd 𝓘(ℝ, E) (b * a) Y) κ -
        Bc (chartAd 𝓘(ℝ, E) b Y) κ) + Bc ζ κ = 0 := fun X Y ζ => by
    have h := LinearMap.congr_fun (LinearMap.mem_ker.1 hκ) ⟨_, (X, Y, ζ), rfl⟩
    simpa [Ψ, F] using h
  set κ₁ := chartAd 𝓘(ℝ, E) b⁻¹ κ with hκ₁
  have h1 : chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * b⁻¹) κ = κ₁ := by
    rw [← sub_eq_zero]
    by_contra h
    refine (hpos _ h).ne' ?_
    have h' := horth (chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * b⁻¹) κ - κ₁) 0 0
    rw [hadj, hadj b, show (b * a * b⁻¹ * a⁻¹)⁻¹ = a * b * a⁻¹ * b⁻¹ by group] at h'
    simp [hκ₁] at h' ⊢
    linarith [hsym (chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * b⁻¹) κ) (chartAd 𝓘(ℝ, E) b⁻¹ κ)]
  have h2 : ∀ Y ∈ t, Bc (chartAd 𝓘(ℝ, E) a Y) κ₁ = Bc Y κ₁ := fun Y hY => by
    have h := horth 0 ⟨Y, hY⟩ 0
    rw [hAd b a, hadj b (chartAd 𝓘(ℝ, E) a Y), hadj b Y] at h
    simpa [sub_eq_zero, hκ₁] using h
  set κ₂ := chartAd 𝓘(ℝ, E) a⁻¹ κ₁ with hκ₂
  have hκ₂t : κ₂ ∈ t := (hreg κ₂).1 <| by
    have h : chartAd 𝓘(ℝ, E) (a * b * a⁻¹) κ₁ = κ₁ := by
      conv_rhs => rw [← h1]
      rw [hκ₁, ← hAd]
    have h' := congrArg (chartAd 𝓘(ℝ, E) a⁻¹) h
    rwa [← hAd, show a⁻¹ * (a * b * a⁻¹) = b * a⁻¹ by group, hAd] at h'
  have hak : chartAd 𝓘(ℝ, E) a κ₂ = κ₁ := chartAd_apply_inv 𝓘(ℝ, E) a κ₁
  have h12 : κ₁ = κ₂ := by
    rw [← sub_eq_zero]
    by_contra h
    refine (hpos _ h).ne' ?_
    have he := h2 κ₂ hκ₂t
    rw [hak] at he
    have he' : Bc κ₂ κ₂ = Bc κ₁ κ₁ := by rw [← hB a κ₂ κ₂, hak]
    simp only [map_sub, sub_apply, hsym κ₁ κ₂, ← he, he']
    ring
  have hκz : κ₁ ∈ z := h12 ▸ ha κ₂ hκ₂t (hak.trans h12)
  have hκ₁0 : Bc κ₁ κ = 0 := by simpa using horth 0 0 ⟨κ₁, hκz⟩
  have : κ₁ = κ := by
    rw [← hfix b κ₁ hκz, hκ₁, chartAd_apply_inv]
  exact hκ0 (by_contra fun h0 => (hpos _ h0).ne' (this ▸ hκ₁0))

variable [ConnectedSpace G]

include hφ hinj hex hexs hex0 hB hsym hpos habel in
/-- **Openness at a regular pair** of the lifted commutator on `G × t`. -/
theorem image_mem_nhds_of_regular (hp : IsCoveringMap p) (hj : Continuous j)
    (hjp : ∀ z, ((j z : G) : G ⧸ Subgroup.center G) = p z)
    (hc : Continuous fun x : G × G => c x.1 x.2) (hjc : ∀ a b, j (c a b) = ⁅a, b⁆) {a : G} {x : E}
    (hx : x ∈ t) (hreg : ∀ y, chartAd 𝓘(ℝ, E) (ex x) y = y ↔ y ∈ t)
    (ha : ∀ η ∈ t, chartAd 𝓘(ℝ, E) a η = η → η ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G)
    {N : Set (G × E)} (hN : N ∈ 𝓝 (a, x)) :
    (fun q : G × E => c q.1 (ex q.2)) '' (N ∩ {q | q.2 ∈ t}) ∈ 𝓝 (c a (ex x)) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set z := Goldman.centerSubmodule 𝓘(ℝ, E) G
  set b := ex x
  let pX := ContinuousLinearMap.fst ℝ E (t × z)
  let pY := t.subtypeL.comp
    ((ContinuousLinearMap.fst ℝ t z).comp (ContinuousLinearMap.snd ℝ E (t × z)))
  let pz := z.subtypeL.comp
    ((ContinuousLinearMap.snd ℝ t z).comp (ContinuousLinearMap.snd ℝ E (t × z)))
  let F' : E × t × z →L[ℝ] E :=
    (chartAd 𝓘(ℝ, E) (b * a * b⁻¹ * a⁻¹)).comp pX - (chartAd 𝓘(ℝ, E) b).comp pX +
      ((chartAd 𝓘(ℝ, E) (b * a)).comp pY - (chartAd 𝓘(ℝ, E) b).comp pY) + pz
  let pair : E × t × z → G × E := fun u => (ex (pX u) * a, x + pY u)
  have hec := hexs.continuous
  have hpair : Continuous pair := by fun_prop
  let Φ : E × t × z → G := fun u => ⁅(pair u).1, ex (pair u).2⁆ * ex (pz u)
  have hΦc : Continuous Φ := by
    simp only [Φ, commutatorElement_def]
    fun_prop
  have hΦ0 : Φ 0 = ⁅a, b⁆ := by simp [Φ, pair, hex0, b]
  have hd : HasStrictFDerivAt (fun u => φ ((Φ 0)⁻¹ * Φ u)) ((repDeriv φ).comp F') 0 := by
    have he : ∀ S : E × t × z →L[ℝ] A, HasStrictFDerivAt (fun u => NormedSpace.exp (S u)) S 0 :=
      fun S => ((show HasStrictFDerivAt NormedSpace.exp (1 : A →L[ℝ] A) (S 0) by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero).comp (0 : E × t × z)
          S.hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun u => rfl)
    set R := repDeriv (E := E) φ
    have hfun : (fun u => φ ((Φ 0)⁻¹ * Φ u)) = fun u => φ (⁅a, b⁆⁻¹) *
        NormedSpace.exp (R.comp pX u) * φ (a * b) * NormedSpace.exp (R.comp pY u) * φ a⁻¹ *
        NormedSpace.exp (-(R.comp pX) u) * NormedSpace.exp (-(R.comp pY) u) * φ b⁻¹ *
        NormedSpace.exp (R.comp pz u) := funext fun u => by
      rw [hΦ0]
      simp [Φ, pair, expMap_add hφ hinj hex (habel x hx _ (SetLike.coe_mem _)), map_inv_expMap hex,
        commutatorElement_def, mul_assoc, hex, b, pY, R]
    rw [hfun]
    refine ((((((((hasStrictFDerivAt_const (φ (⁅a, b⁆⁻¹)) (0 : E × t × z)).mul'
      (he (R.comp pX))).mul' (hasStrictFDerivAt_const (φ (a * b)) _)).mul'
      (he (R.comp pY))).mul' (hasStrictFDerivAt_const (φ a⁻¹) _)).mul'
      (he (-(R.comp pX)))).mul' (he (-(R.comp pY)))).mul'
      (hasStrictFDerivAt_const (φ b⁻¹) _) |>.mul' (he (R.comp pz))).congr_fderiv
      (ContinuousLinearMap.ext fun u => ?_)
    have hc₁ : ∀ (k : G) (w : A), φ k⁻¹ * (φ k * w) = w := fun k w => by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have hc₂ : ∀ (k : G) (w : A), φ k * (φ k⁻¹ * w) = w := fun k w => by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    simp [F', R, repDeriv_chartAd hφ, commutatorElement_def, mul_assoc, hc₁, hc₂]
    abel
  have hsurj : Surjective F' := fun e => by
    obtain ⟨X, Y, ζ, h⟩ := surjective_deriv_of_regular Bc hB hsym hpos hreg ha
      (fun k ζ hζ => chartAd_apply_of_mem_centerSubmodule _ hζ k) e
    exact ⟨(X, Y, ζ), by simpa [F', pX, pY, pz] using h⟩
  obtain ⟨e, hme, hpe⟩ := hp.isLocalHomeomorph (c a b)
  have hp0 : pair 0 = (a, x) := by simp [pair, hex0]
  have hN' : ∀ᶠ u in 𝓝 (0 : E × t × z),
      pair u ∈ N ∧ c (pair u).1 (ex (pair u).2) ∈ e.source := by
    refine (hpair.tendsto' 0 (a, x) hp0).eventually
      (show ∀ᶠ q in 𝓝 (a, x), q ∈ N ∧ c q.1 (ex q.2) ∈ e.source from inter_mem hN ?_)
    exact (hc.comp (continuous_fst.prodMk (hec.comp continuous_snd))).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hme)
  have himg := image_mem_nhds_of_hasStrictFDerivAt hφ hinj hΦc.continuousAt hd hsurj hN'
  rw [hΦ0, ← hjc] at himg
  refine mem_of_superset (inter_mem (e.open_source.mem_nhds hme)
    (hj.continuousAt.preimage_mem_nhds himg)) ?_
  rintro w ⟨hw, u, ⟨huN, hue⟩, hu⟩
  refine ⟨pair u, ⟨huN, t.add_mem hx (SetLike.coe_mem _)⟩, e.injOn hue hw ?_⟩
  rw [← hpe, ← hjp, ← hjp, ← hu, hjc, QuotientGroup.eq]
  simp only [Φ, inv_mul_cancel_left]
  refine Subgroup.mem_center_iff.2 fun g => (commute_expMap hφ hinj hex ?_).eq
  exact chartAd_apply_of_mem_centerSubmodule _ (SetLike.coe_mem _) g

variable (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

omit [ConnectedSpace G] [CompactSpace G] [T2Space G] in
include hB hpos hmax in
/-- An exceptional value needs a non-abelian Lie algebra, of dimension at least three. -/
theorem three_le_finrank_of_mem_exceptionalValues {g : G} (hg : g ∈ exceptionalValues t ex) :
    3 ≤ finrank ℝ E := by
  obtain ⟨u, v, huv⟩ : ∃ u v, structureForm 𝓘(ℝ, E) G u v ≠ 0 := by
    by_contra! h
    rcases hg with ⟨η, -, hηz, -⟩ | ⟨-, -, -, ⟨y, hyt, -⟩, -⟩
    · exact hηz ((mem_centerSubmodule 𝓘(ℝ, E)).2 fun w => h w η)
    · exact hyt (hmax y fun w _ => h w y)
  simpa [finrank_top] using finrank_center_add_three_le Bc hB hpos (z := ⊤) (c := ⊥)
    (fun _ _ _ _ => trivial) bot_le
    (fun e he a _ => by rw [(Submodule.mem_bot ℝ).1 he, map_zero]) (x := u) trivial (y := v)
    trivial huv

omit [ConnectedSpace G] in
/-- The elements of a compact set that fix a non-zero vector of a subspace form a compact set. -/
theorem isCompact_setOf_exists_fixed {K : Set G} (hK : IsCompact K) (W : Submodule ℝ E) :
    IsCompact {g | g ∈ K ∧ ∃ w ∈ W, w ≠ 0 ∧ chartAd 𝓘(ℝ, E) g w = w} := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hc : IsClosed {q : G × E | chartAd 𝓘(ℝ, E) q.1 q.2 = q.2} := isClosed_eq
    ((continuous_chartAd.comp continuous_fst).clm_apply continuous_snd) continuous_snd
  have h := ((hK.prod ((isCompact_sphere (0 : E) 1).inter_right
    W.closed_of_finiteDimensional)).inter_right hc).image continuous_fst
  convert h using 1
  ext g
  constructor
  · rintro ⟨hg, w, hw, hw0, hfix⟩
    refine ⟨(g, ‖w‖⁻¹ • w), ⟨⟨hg, ?_, W.smul_mem _ hw⟩, ?_⟩, rfl⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    · simp [hfix]
  · rintro ⟨⟨g', w⟩, ⟨⟨hg, hs, hw⟩, hfix⟩, rfl⟩
    exact ⟨hg, w, hw, fun h0 => by simp [h0] at hs, hfix⟩

omit [ConnectedSpace G] in
include hφ hinj hex hexs hex0 habel hmax in
/-- The exponential image of a maximal abelian subspace is closed. -/
theorem isClosed_image_expMap : IsClosed (ex '' (t : Set E)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  refine isClosed_of_closure_subset fun g hg => ?_
  have hgt : ∀ y ∈ t, chartAd 𝓘(ℝ, E) g y = y := fun y hy => by
    have hcl : IsClosed {k : G | chartAd 𝓘(ℝ, E) k y = y} :=
      isClosed_eq (continuous_chartAd.clm_apply continuous_const) continuous_const
    refine closure_minimal ?_ hcl hg
    rintro _ ⟨v, hv, rfl⟩
    exact chartAd_expMap_eq_self hφ hinj hex (habel v hv y hy)
  have h := eventually_bracket_eq_zero_of_chartAd_expMap_eq (E := E) hφ hinj hex
  have hS := expMap_mul_image_mem_nhds hφ hinj hex hexs hex0 (V := ⊤) (C := ⊥)
    (sup_bot_eq (a := ⊤)) g (prod_mem_nhds ((continuous_subtype_val.tendsto' 0 0 rfl).eventually h)
      (univ_mem (f := 𝓝 (0 : (⊥ : Submodule ℝ E)))))
  obtain ⟨_, ⟨⟨v, u⟩, ⟨hv, -⟩, rfl⟩, x, hx, hxe⟩ := mem_closure_iff_nhds.1 hg _ hS
  simp only [(Submodule.mem_bot ℝ).1 u.2, hex0, mul_one] at hxe
  have hvt : (v : E) ∈ t := by
    refine hmax v fun y hy => ?_
    rw [structureForm_swap, hv y ?_, neg_zero]
    have h := chartAd_expMap_eq_self hφ hinj hex (habel x hx y hy)
    rw [hxe, chartAd_mul, ContinuousLinearMap.comp_apply] at h
    have h' := congrArg (chartAd 𝓘(ℝ, E) g⁻¹) (h.trans (hgt y hy).symm)
    simpa [← ContinuousLinearMap.comp_apply, ← chartAd_mul] using h'
  refine ⟨x - v, t.sub_mem hx hvt, mul_right_cancel (b := ex (v : E)) ?_⟩
  rw [← expMap_add hφ hinj hex (habel _ (t.sub_mem hx hvt) _ hvt), sub_add_cancel]
  exact hxe

include hφ hinj hex hexs hex0 hB hsym hpos habel hmax in
/-- **Regular pairs over all other values.** A point of `P` over no exceptional value is the
lifted commutator of a pair `(a, ex x)` with `x ∈ t` such that `ex x` fixes exactly `t` and `a`
fixes only central vectors of `t`. -/
theorem exists_regular_pair [T2Space P] [SimplyConnectedSpace P] (hp : IsCoveringMap p)
    (hj : Continuous j) (hjp : ∀ z, ((j z : G) : G ⧸ Subgroup.center G) = p z)
    (hc : Continuous fun x : G × G => c x.1 x.2) (hjc : ∀ a b, j (c a b) = ⁅a, b⁆) {m : P}
    (hm : j m ∉ exceptionalValues t ex) :
    ∃ (a : G) (x : E), x ∈ t ∧ c a (ex x) = m ∧
      (∀ y, chartAd 𝓘(ℝ, E) (ex x) y = y ↔ y ∈ t) ∧
      ∀ η ∈ t, chartAd 𝓘(ℝ, E) a η = η → η ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  set z := Goldman.centerSubmodule 𝓘(ℝ, E) G
  set I := (fun q : G × E => c q.1 (ex q.2)) '' {q | q.2 ∈ t} with hI
  -- pairs over other values are regular
  have hgood : ∀ a, ∀ x ∈ t, j (c a (ex x)) ∉ exceptionalValues t ex →
      (∀ y, chartAd 𝓘(ℝ, E) (ex x) y = y ↔ y ∈ t) ∧
        ∀ η ∈ t, chartAd 𝓘(ℝ, E) a η = η → η ∈ z := by
    intro a x hx hax
    rw [hjc] at hax
    have hxt : ∀ y ∈ t, chartAd 𝓘(ℝ, E) (ex x) y = y := fun y hy =>
      chartAd_expMap_eq_self hφ hinj hex (habel x hx y hy)
    refine ⟨fun y => ⟨fun hy => by_contra fun hyt => hax (.inr ⟨a, x, hx, ⟨y, hyt, hy⟩, 0,
      z.zero_mem, by rw [hex0, mul_one]⟩), hxt y⟩, fun η hη hfix => by_contra fun hηz =>
      hax (.inl ⟨η, hη, hηz, ?_⟩)⟩
    have hinv : ∀ k : G, chartAd 𝓘(ℝ, E) k η = η → chartAd 𝓘(ℝ, E) k⁻¹ η = η := fun k h => by
      conv_lhs => rw [← h]
      simpa using chartAd_apply_inv 𝓘(ℝ, E) k⁻¹ η
    simp only [commutatorElement_def, chartAd_mul, ContinuousLinearMap.comp_apply, hxt η hη,
      hinv _ (hxt η hη), hfix, hinv _ hfix]
  -- the image is closed
  have hIc : IsClosed I := by
    rw [show I = (fun q : G × G => c q.1 q.2) '' univ ×ˢ (ex '' (t : Set E)) by
      rw [hI]; ext w; simp]
    exact ((isCompact_univ.prod (isClosed_image_expMap hφ hinj hex hexs hex0 habel
      hmax).isCompact).image hc).isClosed
  -- a regular pair exists
  obtain ⟨n, -, hn⟩ := exists_normalizer_fixed_central Bc hB hsym hpos habel hmax
  obtain ⟨X₀, hX₀, hregX⟩ := exists_regular_vector Bc hB hpos habel hmax
  obtain ⟨x₀, hx₀, hreg₀⟩ : ∃ x ∈ t, ∀ y, chartAd 𝓘(ℝ, E) (ex x) y = y ↔ y ∈ t := by
    have hlim : Tendsto (fun r : ℝ => r • X₀) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ X₀)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨r, hsmall, hr⟩ := ((hlim.eventually
      (eventually_bracket_eq_zero_of_chartAd_expMap_eq hφ hinj hex)).and self_mem_nhdsWithin).exists
    refine ⟨r • X₀, t.smul_mem r hX₀, fun y => ⟨fun hy => (hregX y).1 ?_, fun hy =>
      chartAd_expMap_eq_self hφ hinj hex (habel _ (t.smul_mem r hX₀) y hy)⟩⟩
    have h := hsmall y hy
    rw [map_smul, smul_apply, smul_eq_zero] at h
    exact h.resolve_left hr
  have hnI : c n (ex x₀) ∈ interior I := mem_interior_iff_mem_nhds.2
    (mem_of_superset (image_mem_nhds_of_regular hφ hinj hex hexs hex0 Bc hB hsym hpos habel hp hj
      hjp hc hjc hx₀ hreg₀ hn univ_mem) (image_mono inter_subset_right))
  -- the rest is connected and dense
  have hrest : IsPreconnected (j ⁻¹' exceptionalValues t ex)ᶜ ∧
      Dense (j ⁻¹' exceptionalValues t ex)ᶜ := by
    rcases (exceptionalValues t ex).eq_empty_or_nonempty with h | ⟨g, hg⟩
    · rw [h, preimage_empty, compl_empty]
      exact ⟨isPreconnected_univ, dense_univ⟩
    have h3 := three_le_finrank_of_mem_exceptionalValues Bc hB hpos hmax hg
    obtain ⟨f, D, hfD, hcov⟩ :=
      exists_cover_exceptionalValues hφ hinj hex hexs hex0 Bc hB hpos habel hmax hsym
    exact isPreconnected_compl_preimage hφ hinj hex hexs hex0 hp hjp
      (fun g hg ζ hζ => mul_expMap_mem_exceptionalValues hφ hinj hex hg hζ)
      (k := finrank ℝ E - 2) (by omega) hfD hcov
  have hsub : (j ⁻¹' exceptionalValues t ex)ᶜ ∩ I ⊆ interior I := by
    rintro _ ⟨hw, ⟨a, x⟩, hx, rfl⟩
    obtain ⟨h1, h2⟩ := hgood a x hx hw
    exact mem_interior_iff_mem_nhds.2 (mem_of_superset (image_mem_nhds_of_regular hφ hinj hex hexs
      hex0 Bc hB hsym hpos habel hp hj hjp hc hjc hx h1 h2 univ_mem)
        (image_mono inter_subset_right))
  have hall : (j ⁻¹' exceptionalValues t ex)ᶜ ⊆ interior I := by
    refine hrest.1.subset_left_of_subset_union isOpen_interior hIc.isOpen_compl
      (disjoint_compl_right_iff_subset.2 interior_subset) (fun w hw => ?_) ?_
    · by_cases h : w ∈ I
      exacts [.inl (hsub ⟨hw, h⟩), .inr h]
    · rw [inter_comm]
      exact hrest.2.inter_open_nonempty _ isOpen_interior ⟨_, hnI⟩
  obtain ⟨⟨a, x⟩, hx, hax⟩ := interior_subset (hall hm)
  exact ⟨a, x, hx, hax, hgood a x hx (by rwa [show c a (ex x) = m from hax])⟩

include hφ hinj hex hexs hex0 hB hsym hpos habel hmax in
/-- **Small sets of values.** Some closed set of the quotient by the centre, empty or of
codimension at least two, contains the images of all exceptional values. -/
theorem exists_smallValues :
    ∃ S : Set (G ⧸ Subgroup.center G), IsClosed S ∧
      (S.Nonempty → finrank ℝ E - 2 + 1 < finrank ℝ E) ∧
      (∃ (f : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E - 2)) → G)
        (D : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 2)))),
        (∀ i, IsOpen (D i) ∧ ContMDiffOn
          𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 2))) 𝓘(ℝ, E) 1 (f i) (D i)) ∧
        ((↑) : G → G ⧸ Subgroup.center G) ⁻¹' S ⊆ ⋃ i, f i '' D i) ∧
      ∀ g ∈ exceptionalValues t ex, (g : G ⧸ Subgroup.center G) ∈ S := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  set z := Goldman.centerSubmodule 𝓘(ℝ, E) G
  refine ⟨((↑) : G → G ⧸ Subgroup.center G) '' exceptionalValues t ex, ?_, ?_, ?_,
    fun g hg => mem_image_of_mem _ hg⟩
  · have : IsClosed (Subgroup.center G : Set G) := isClosed_center G
    have hfix : ∀ (k : G), ∀ ζ ∈ z, chartAd 𝓘(ℝ, E) k ζ = ζ := fun k ζ hζ =>
      chartAd_apply_of_mem_centerSubmodule _ hζ k
    have hzt : z ≤ t := fun ζ hζ => hmax ζ fun x _ => (mem_centerSubmodule 𝓘(ℝ, E)).1 hζ x
    have hzc : ∀ ζ ∈ z, ex ζ ∈ Subgroup.center G := fun ζ hζ =>
      Subgroup.mem_center_iff.2 fun g => (commute_expMap hφ hinj hex (hfix g ζ hζ)).eq
    obtain ⟨V, hV⟩ := z.exists_isCompl
    obtain ⟨U, hU⟩ := t.exists_isCompl
    set K₁ := {g : G | g ∈ univ ∧ ∃ w ∈ t ⊓ V, w ≠ 0 ∧ chartAd 𝓘(ℝ, E) g w = w}
    set K₂ := {b : G | b ∈ ex '' (t : Set E) ∧ ∃ w ∈ U, w ≠ 0 ∧ chartAd 𝓘(ℝ, E) b w = w}
    rw [show ((↑) : G → G ⧸ Subgroup.center G) '' exceptionalValues t ex =
        (↑) '' (K₁ ∪ (fun q : G × G => ⁅q.1, q.2⁆) '' (univ ×ˢ K₂)) from ?_]
    · have hK₂ : IsCompact K₂ := isCompact_setOf_exists_fixed
        (isClosed_image_expMap hφ hinj hex hexs hex0 habel hmax).isCompact U
      exact (((isCompact_setOf_exists_fixed isCompact_univ _).union ((isCompact_univ.prod hK₂).image
        (by simp only [commutatorElement_def]; fun_prop))).image
          QuotientGroup.continuous_mk).isClosed
    refine Subset.antisymm (image_subset_iff.2 ?_) (image_mono ?_)
    · rintro g (⟨η, hη, hηz, hg⟩ | ⟨a, x, hx, ⟨y, hyt, hy⟩, ζ, hζ, rfl⟩)
      · obtain ⟨ζ, hζ, v, hv, rfl⟩ :=
          Submodule.mem_sup.1 (hV.sup_eq_top ▸ Submodule.mem_top (x := η))
        rw [map_add, hfix g ζ hζ] at hg
        exact mem_image_of_mem _ (.inl ⟨mem_univ g, v, ⟨by simpa using t.sub_mem hη (hzt hζ), hv⟩,
          fun h => hηz (by rw [h, add_zero]; exact hζ), add_left_cancel hg⟩)
      · obtain ⟨τ, hτ, w, hw, rfl⟩ :=
          Submodule.mem_sup.1 (hU.sup_eq_top ▸ Submodule.mem_top (x := y))
        rw [map_add, chartAd_expMap_eq_self hφ hinj hex (habel x hx τ hτ)] at hy
        exact ⟨⁅a, ex x⁆, .inr ⟨(a, ex x), ⟨mem_univ a, mem_image_of_mem ex hx, w, hw,
          fun h => hyt (by rw [h, add_zero]; exact hτ), add_left_cancel hy⟩, rfl⟩,
          QuotientGroup.eq.2 (by rw [inv_mul_cancel_left]; exact hzc ζ hζ)⟩
    · rintro g (⟨-, w, hw, hw0, hg⟩ | ⟨⟨a, b⟩, ⟨-, ⟨x, hx, rfl⟩, w, hw, hw0, hb⟩, rfl⟩)
      · exact .inl ⟨w, hw.1, fun hwz => hw0 (hV.disjoint.eq_bot.le ⟨hwz, hw.2⟩), hg⟩
      · exact .inr ⟨a, x, hx, ⟨w, fun hwt => hw0 (hU.disjoint.eq_bot.le ⟨hwt, hw⟩), hb⟩, 0,
          z.zero_mem, by rw [hex0, mul_one]⟩
  · rintro ⟨_, g, hg, -⟩
    have := three_le_finrank_of_mem_exceptionalValues Bc hB hpos hmax hg
    omega
  · obtain ⟨f, D, hfD, hcov⟩ :=
      exists_cover_exceptionalValues hφ hinj hex hexs hex0 Bc hB hpos habel hmax hsym
    exact exists_cover_saturation hφ hinj hex hexs hex0
      (fun g hg ζ hζ => mul_expMap_mem_exceptionalValues hφ hinj hex hg hζ) hfD hcov

end Goldman.CompactErgodicity
