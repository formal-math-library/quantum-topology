/-
The family of the second side, based at a point of the collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CriticalFamily

/-!
# The based family of the second side

The transforms of the flat connections of the second side by unit maps, normalised to be one at a
point over the base of the collar, are a smooth family of connections flat on that side, and on the
levels above a height they have the values of that side restricted along its words.

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_secondFamily`: the family.
-/

noncomputable section

open Set Filter Topology InstantonFloer.Closed Canon.CassonHeegaard SU2Rep
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)
  {o' : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o')
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The based family of the second side.**  For `B` flat on the second side and zero near the
base line with values `q v` there, and unit maps `f` on a set of parameters `O`, the transforms
`G` by the maps normalised at `collar (base, r)` are flat on the second side and have the values
of `q` on the level `r`. -/
theorem exists_secondFamily {B : W → Form M}
    (hB : (∀ v, IsConnection (B v)) ∧ ∀ c, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : W × M => B p.1 c p.2)
    (hBf : ∀ v, ∀ z ∈ C.heights (Ioi (-1)) ∪ C.V, ∀ c, starCurvature e (B v) c z = 0)
    (hline : ∀ v h, ∀ᶠ z in 𝓝 (C.collar (C.base, h)), ∀ c, B v c z = 0)
    {q : Fin g → W → ℍ[ℝ]}
    (hval : ∀ v, ∀ τ : PathTransport C.V (unitary ℍ[ℝ]),
      IsFlatTransport e (B v) Subtype.val τ → ∀ i,
        (C.rightTuple τ i : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix (q i v))
    {O : Set W} (hO : IsOpen O) {f : W × M → ℍ[ℝ]}
    (hf : ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f (O ×ˢ univ))
    (hn : ∀ p ∈ O ×ˢ (univ : Set M), ‖f p‖ = 1) {r : ℝ} (hr : -1 < r) :
    ∃ (G : W → Form M) (b : W → SUTwoTuple (Fin g)),
      (∀ v ∈ O, IsConnection (G v)) ∧
      (∀ c, ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : W × M => G p.1 c p.2) (O ×ˢ univ)) ∧
      (∀ v ∈ O, ∀ z ∈ C.heights (Ioi (-1)) ∪ C.V, ∀ c, starCurvature e (G v) c z = 0) ∧
      (∀ v, f (v, C.collar (C.base, r)) = 1 →
        G v = gaugeTransform e (fun z => f (v, z)) (B v)) ∧
      (∀ v i, (b v i : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix (q i v)) ∧
      (∀ v ∈ O, ∀ τ : PathTransport C.surface (unitary ℍ[ℝ]),
        IsFlatTransport e (G v) (fun p => C.collar (p, r)) τ →
          C.levelTuple τ = restriction C.rightWord (b v)) ∧
      ∀ v ∈ O, ∀ a : ℝ, 0 ≤ a → ∀ τ : PathTransport (C.above a) (unitary ℍ[ℝ]),
        IsFlatTransport e (G v) Subtype.val τ →
          ∀ l : C(C.surface, ↥(C.above a)), (∀ p, (l p : M) = C.collar (p, r)) →
            C.levelTuple (τ.comap l) = restriction C.rightWord (b v) := by
  set x₀ : M := C.collar (C.base, r)
  set g' : W × M → ℍ[ℝ] := fun p => star (f (p.1, x₀)) * f p
  have hg' : ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g' (O ×ˢ univ) := by
    obtain ⟨L, hL⟩ := exists_clm_eq_star
    have h0 : ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : W × M => L (f (p.1, x₀))) (O ×ˢ univ) :=
      L.contMDiff.comp_contMDiffOn (hf.comp (contMDiff_fst.prodMk contMDiff_const).contMDiffOn
        fun p hp => ⟨hp.1, trivial⟩)
    refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.comp_contMDiffOn
      (h0.prodMk_space hf)).congr fun p _ => ?_
    simp [g', hL]
  have hn' : ∀ p ∈ O ×ˢ (univ : Set M), ‖g' p‖ = 1 := fun p hp => by
    show ‖star (f (p.1, x₀)) * f p‖ = 1
    rw [norm_mul, norm_star, hn (p.1, x₀) ⟨hp.1, trivial⟩, hn p hp, one_mul]
  have hVc : CompactSpace C.V := isCompact_iff_compactSpace.1 C.splitting.isClosed_right.isCompact
  have hnear : ∀ v, ∀ z ∈ C.V, ∀ᶠ z' in 𝓝 z, ∀ c, starCurvature e (B v) c z' = 0 := fun v z hz => by
    by_cases hU : z ∈ C.U
    · obtain ⟨⟨p, h⟩, ⟨-, rfl : h = 0⟩, rfl⟩ := C.inter_subset ⟨hU, hz⟩
      exact eventually_of_mem ((C.isOpen_heights isOpen_Ioi).mem_nhds (C.collar_mem_heights.2
        (show (0 : ℝ) ∈ Ioi (-1) by norm_num))) fun z' h' => hBf v z' (Or.inl h')
    · exact eventually_of_mem (C.splitting.isClosed_left.isOpen_compl.mem_nhds hU) fun z' h' =>
        hBf v z' (Or.inr ((C.splitting.union_eq_univ.ge (mem_univ z')).resolve_left h'))
  choose τV hτV using fun v =>
    exists_isFlatTransport (X := ↥C.V) (hB.1 v) continuous_subtype_val fun z => hnear v z z.2
  have hflat : ∀ v ∈ O, ∀ z ∈ C.heights (Ioi (-1)) ∪ C.V, ∀ c,
      starCurvature e (gaugeTransform e (fun y => g' (v, y)) (B v)) c z = 0 := fun v hv z hz c => by
    rw [starCurvature_gaugeTransform e (mem_gaugeGroup_slice hO hg' hn' hv) (hB.1 v),
      hBf v z hz c, mul_zero, zero_mul]
  have hlev : ∀ p : C.surface, C.collar (p, r) ∈ C.heights (Ioi (-1)) := fun p =>
    C.collar_mem_heights.2 hr
  have hj : Continuous fun p : C.surface => C.collar (p, r) :=
    C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  have htup : ∀ v ∈ O, ∀ τ : PathTransport C.surface (unitary ℍ[ℝ]),
      IsFlatTransport e (gaugeTransform e (fun y => g' (v, y)) (B v))
        (fun p => C.collar (p, r)) τ →
      C.levelTuple τ = restriction C.rightWord (C.rightTuple (τV v)) := fun v hv τ hτ => by
    have hfl : ∀ p, ∀ᶠ y in 𝓝 (C.collar (p, r)), ∀ c, starCurvature e (B v) c y = 0 := fun p =>
      eventually_of_mem ((C.isOpen_heights isOpen_Ioi).mem_nhds (hlev p)) fun y hy =>
        hBf v y (Or.inl hy)
    obtain ⟨σ, hσ⟩ := exists_isFlatTransport (hB.1 v) hj hfl
    have hmem := mem_gaugeGroup_slice hO hg' hn' hv
    obtain ⟨k, hk⟩ := exists_unitary_eq hmem.2
    have hkf : (fun y => (k y : ℍ[ℝ])) = fun y => g' (v, y) := funext hk
    rw [← hkf] at hτ hmem
    have heq := hτ.unique (isConnection_gaugeTransform e hmem (hB.1 v)) hj
      (fun p => eventually_of_mem ((C.isOpen_heights isOpen_Ioi).mem_nhds (hlev p)) fun y hy c => by
        rw [hkf]
        exact hflat v hv y (Or.inl hy) c)
      (hσ.gauge (hB.1 v) hj hfl hmem)
    have hk1 : k (C.collar (C.base, r)) = 1 := Subtype.ext <| by
      rw [hk]
      show star (f (v, x₀)) * f (v, x₀) = _
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn _ ⟨hv, trivial⟩]
      simp
    have hσt : C.levelTuple (σ.gauge (k ∘ fun p => C.collar (p, r))) = C.levelTuple σ := by
      funext j
      simp [levelTuple, PathTransport.holonomyHom_gauge, hk1]
    rw [heq, hσt]
    exact C.levelTuple_eq_restriction_of_flat e (hB.1 v) (hBf v) (hline v) hr (hτV v) hσ
  refine ⟨fun v => gaugeTransform e (fun y => g' (v, y)) (B v), fun v => C.rightTuple (τV v),
    fun v hv => isConnection_gaugeTransform e (mem_gaugeGroup_slice hO hg' hn' hv) (hB.1 v),
    contMDiffOn_gaugeTransform_family e hO hg' hn' hB.2, hflat, fun v hv => ?_,
    fun v i => hval v (τV v) (hτV v) i, htup, fun v hv a _ τ hτ l hl => htup v hv _ ?_⟩
  · show gaugeTransform e (fun y => star (f (v, x₀)) * f (v, y)) (B v) = _
    simp only [x₀, hv, star_one, one_mul]
  · convert hτ.comap l using 1
    exact funext fun p => (hl p).symm

end FarTopology.InstantonClosed.Casson.CollarLayers

end
