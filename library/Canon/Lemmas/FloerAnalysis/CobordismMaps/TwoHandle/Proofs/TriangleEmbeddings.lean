/-
The pairs of a triangle quadruple as diagrams of three based fillings.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.PairReadings
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureNear
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.SURG.FillingPointMove
import Canon.Lemmas.FloerAnalysis.SURG.FillingScale
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LongitudeCore
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleCoordinatesTransport
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleGeneratorTriangles
import Canon.Lemmas.Knot.TubeScaleOrientation

/-!
# The embedded pairs of the surgery triangle

For a knot with an oriented framed tube and based fillings of the slopes of the meridian, the
middle curve and the longitude, with basepoints at one point off the tube, there is a model of the
surgery triangle whose pairs with the lower circles lie in the three based manifolds by one map of
the surface, with one lower body, both off the tube; the knot is the core dual to the last family.
The model lies on a thicker tube.  The complex structure is chosen after the frame, generic near the
crossings with the coarse picture, so that no sphere passes through a generator for any small width;
the basepoint is moved by one compactly supported diffeomorphism of the exterior (Ozsváth and Szabó,
*Holomorphic disks and three-manifold invariants: properties and applications*, §9).

## Main results

* `FloerAnalysis.TwoHandle.exists_triangle_pairEmbeddings`: the three embedded pairs.
-/

open scoped Manifold ContDiff
open Set Function Manifold3
open FloerAnalysis.Surgery FloerAnalysis.Diag
open HeegaardFloer (torus IsComplexHeegaardDiagram)

noncomputable section

namespace FloerAnalysis.TwoHandle

/-- **Spheres through generators near generic crossings.**  If the crossings of two families lie
near distinct points of a finite set, each only near those of its own lower circle, then no sphere
passes through their generators. -/
theorem sphere_eq_const_of_near {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {A B : Fin d → Set S}
    (hA : Pairwise (Disjoint on A)) {P : Set S} {W : S → Set S}
    (hown : ∀ i, ∀ c ∈ P, ∀ x ∈ A i, x ∈ W c → c ∈ A i)
    (hcov : (⋃ i, A i) ∩ (⋃ j, B j) ⊆ ⋃ c ∈ P, W c)
    (hW : ∀ c : Fin d → S, Injective c → (∀ i, c i ∈ P) → ∀ a : Fin d → S,
      (∀ i, a i ∈ W (c i)) → ∀ f f' : ℂ → SymmetricProductSpace S d,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) f' →
        (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) → f 0 = SymmetricProductSpace.mk a → ∀ z, f z = f 0)
    (u v : ℂ → SymmetricProductSpace S d) (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v) (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹)
    (h0 : u 0 ∈ torus A ∩ torus B) : ∀ z, u z = u 0 := by
  obtain ⟨⟨p, hp, e⟩, hmem⟩ := h0
  obtain ⟨p', hp', e'⟩ := hmem
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 (e'.trans e.symm)
  have hc : ∀ i, ∃ c ∈ P, p i ∈ W c := fun i => mem_iUnion₂.1 (hcov
    ⟨mem_iUnion.2 ⟨i, hp i⟩, mem_iUnion.2 ⟨σ i, hσ ▸ hp' (σ i)⟩⟩) |>.imp fun c h => ⟨h.1, h.2⟩
  choose c hcP hcW using hc
  have hcA : ∀ i, c i ∈ A i := fun i => hown i (c i) (hcP i) (p i) (hp i) (hcW i)
  exact hW c (fun i j hij => by_contra fun hne =>
    disjoint_left.1 (hA hne) (hcA i) (hij ▸ hcA j)) hcP p hcW u v hu hv huv e.symm

/-- The one basepoint of a quadruple of the triangle. -/
instance {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
    {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) :
    Subsingleton (Fin (F.quadruple h hS hc).k) :=
  inferInstanceAs (Subsingleton (Fin 1))

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {X₀ X₁ X₂ : BasedThreeManifold}

/-- A diffeomorphism `Θ` of the manifold carries a diagram on a surface included by `ι` to one on
the surface included by `Θ ∘ ι`. -/
theorem isComplexHeegaardDiagram_of_comp {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {U U' : Set M} {a b : Fin (d + 1 - 1) → Circle → S} {w : S}
    {ι ι' : S → M} (h : IsComplexHeegaardDiagram oM d 1 U U' (fun k => ι ∘ a k) (fun k => ι ∘ b k)
      (ι ∘ fun _ => w) ι) (Θ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hΘ : oM.Preserves oM Θ)
    (hι : ∀ x, Θ (ι x) = ι' x) :
    IsComplexHeegaardDiagram oM d 1 (Θ '' U) (Θ '' U') (fun k => ι' ∘ a k) (fun k => ι' ∘ b k)
      (fun _ => ι' w) ι' := by
  obtain rfl : Θ ∘ ι = ι' := funext hι
  exact h.map_diffeomorph Θ hΘ

omit [CompactSpace Y] [ConnectedSpace Y] in
/-- The lower piece for a thicker tube under motions of a filling and of the manifold that agree on
the complement of the knot. -/
theorem image_lowerBody_scale {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {p q r s : ℤ} (F : Filling oY T p q r s M oM) {t : ℕ}
    {φ : Fin t → EuclideanSpace ℝ (Fin 3) → Y} {Θ : M → M} {Ψ : Y → Y}
    (h : ∀ z ∈ K.complement, Θ (F.extend z) = F.extend (Ψ z)) :
    Θ '' (F.scale two_pos).lowerBody φ =
      F.extend '' (Ψ '' tunnelExterior (T.scale 2 two_pos.ne') φ) := by
  rw [Filling.lowerBody, F.extend_scale, image_image, image_image]
  exact image_congr fun z hz => h z (tunnelExterior_subset_complement hz)

omit [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The exterior of a tube of twice the radius with tunnels is off the closed tube. -/
theorem disjoint_closedTube_tunnelExterior (T : Knot.Tube K) {t : ℕ}
    (φ : Fin t → EuclideanSpace ℝ (Fin 3) → Y) :
    Disjoint T.closedTube (tunnelExterior (T.scale 2 two_pos.ne') φ) := by
  set T' := T.scale 2 two_pos.ne'
  have hext : tunnelExterior T' φ ⊆ T'.exterior := closure_minimal (compl_subset_compl.2
    ((T'.closedTube_eq ▸ subset_union_left).trans subset_union_left)) T'.isClosed_exterior
  refine disjoint_left.2 fun x hx hx' => hext hx' ?_
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨i, (t, w / 2), ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
    linarith
  · rw [T.scale_apply]
    exact congrArg (fun v => T i (t, v)) (by push_cast; ring)

/-- **The embedded pairs of the surgery triangle.**  Let three based manifolds be fillings of the
slopes of the meridian, the middle curve and the longitude of a framed knot, based at the images
of one point `y` off the closed tube.  Then there are a frame with admissible coarse picture, a map
`ι` of its surface off the closed tube and a body `B` off it, such that `ι` carries the meridian of
the frame to a curve homotopic to the knot, for small widths the knot is the core dual to the third
family off `B` and, for admissible quadruples, the pairs with the lower circles are embedded in the
three manifolds by `ι` with the lower body `B`. -/
theorem exists_triangle_pairEmbeddings (hT : T.PreservesOrientation oY)
    (F₀ : Filling oY T 0 1 (-1) 0 X₀.carrier X₀.orientation)
    (F₁ : Filling oY T 1 1 0 1 X₁.carrier X₁.orientation)
    (F₂ : Filling oY T 1 0 0 1 X₂.carrier X₂.orientation) (y : K.complement)
    (hy : (y : Y) ∉ T.closedTube) (h₀ : F₀.extend y = X₀.basepoint)
    (h₁ : F₁.extend y = X₁.basepoint) (h₂ : F₂.extend y = X₂.basepoint) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (_ : CompactSpace S) (_ : ConnectedSpace S) (n : ℕ)
      (F : TriangleFrame S n) (hS : _root_.Surface.IsOfType S (n + 1) 0 0),
      (∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
        (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
        ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) ∧
      ∃ (ι : S → Y) (B : Set Y), (∀ x, ι x ∉ T.closedTube) ∧ Disjoint T.closedTube B ∧
        (∃ (a : ℝ) (h : ℝ × ℝ → Y), Continuous h ∧ (∀ r s, h (r, s + 1) = h (r, s)) ∧
          ∀ s, h (0, s) = K 0 (a - 2 * Real.pi * s) ∧ h (1, s) = ι (F.torus (0, s))) ∧ ∃ ε₂ > 0,
        ∀ (Q K' : Set S) (circ : S → Fin (n + 1)) (lo hi : S → ℝ)
          (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) (ε : ℝ)
          (hε : 0 < ε) (hε' : ε ≤ 1) (hs : F.IsSmall Q K' circ lo hi ch q hε hε'), ε < ε₂ →
          TurnedTwoHandleTriple.IsDualCore (closure Bᶜ) (fun k => ι ∘ F.longitudeSystem ε k)
            (range (K 0)) ∧
          ∃ hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ,
            ∀ (Δ : MultiAnalyticData (F.quadruple hs hS hc)),
              (F.quadruple hs hS hc).IsAdmissible →
              ∃ (E₀ : PairEmbedding X₀ Δ ⟨0, Nat.one_pos⟩ (show (0 : Fin 4) < 1 by decide))
                (E₁ : PairEmbedding X₁ Δ ⟨0, Nat.one_pos⟩ (show (0 : Fin 4) < 2 by decide))
                (E : PairEmbedding X₂ Δ ⟨0, Nat.one_pos⟩ (show (0 : Fin 4) < 3 by decide)),
                E₀.inclusion = F₀.extend ∘ ι ∧ E₁.inclusion = F₁.extend ∘ ι ∧
                  E.inclusion = F₂.extend ∘ ι ∧ E₀.lowerBody = F₀.extend '' B ∧
                  E₁.lowerBody = F₁.extend '' B ∧ E.lowerBody = F₂.extend '' B := by
  classical
  -- the frame of a thicker tube
  set T₂ := T.scale 2 two_pos.ne'
  have hT₂ : T₂.PreservesOrientation oY := Knot.Tube.scale_preservesOrientation hT two_pos
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S₀, _, _, _, _, _, _, oS₀, Φ₀, a₀, θ₀, R, F', hφ, hH, h,
    hoS₀, hΦ₀, -, H₀, hFr, hαD, ⟨U, T', -, -, hfing, hU⟩, -⟩ := exists_triangleFrame (oY := oY) hT₂
  have hext := disjoint_closedTube_tunnelExterior T φ
  have hfin : (circleSet F'.lower ∩ circleSet F'.coarseSystem).Finite := F'.finite_lower_coarse
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, hS, hΦ, W, hW, hWP, hgen⟩ :=
    exists_generic_complexStructure_near (h.isOfType hT₂ hφ hH) oX (hfin.image Φ₀)
  set e : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := Φ₀.trans Φ.symm with he
  have hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := fun x =>
    det_mfderiv_pos_of_preserves hoS₀ hoS ((hΦ.diffeomorph_symm (Φ₀ x)).comp (hΦ₀ x)
      (Φ.symm.mdifferentiable (by simp) _) (Φ₀.mdifferentiable (by simp) _))
  have hι : (Diag.level C ∘ Φ) ∘ ⇑e = Diag.level C ∘ Φ₀ := funext fun x =>
    congrArg (Diag.level C) (Φ.apply_symm_apply (Φ₀ x))
  set F := F'.transport e hpos with hF
  have H : IsTriangleCoordinates T₂ φ (Diag.level C ∘ Φ) a₀ θ₀ R F.band F.torus :=
    H₀.transport e hpos hι
  have hαD' : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T₂ φ)
      ((Diag.level C ∘ Φ) '' range (F.lower k)) := fun k => by
    rw [show (Diag.level C ∘ Φ) '' range (F.lower k) = (Diag.level C ∘ Φ₀) '' range (F'.lower k) by
      rw [← range_comp, ← range_comp, ← hι]; rfl]
    exact hαD k
  -- the neighbourhoods of the coarse crossings, cut down to their own circles
  set P : Set S := circleSet F.lower ∩ circleSet F.coarseSystem with hP
  have hPW : ∀ c ∈ P, Φ c ∈ Φ₀ '' (circleSet F'.lower ∩ circleSet F'.coarseSystem) := by
    intro c hc
    rw [hP, TriangleFrame.circleSet_lower_transport,
      TriangleFrame.circleSet_coarseSystem_transport, ← image_inter (f := ⇑e) e.injective] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact ⟨x, hx, (Φ.apply_symm_apply _).symm⟩
  set V : S → Set S := fun c =>
    Φ ⁻¹' W (Φ c) ∩ ⋂ (k : Fin (n + 1)) (_ : c ∉ range (F.lower k)), (range (F.lower k))ᶜ with hV
  have hVo : ∀ c, IsOpen (V c) := fun c => ((hW _).preimage Φ.continuous).inter
    (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      (isCompact_range (F.lower_isSmoothEmbedding k).contMDiff.continuous).isClosed.isOpen_compl)
  have hown : ∀ k, ∀ c ∈ P, ∀ x ∈ range (F.lower k), x ∈ V c → c ∈ range (F.lower k) :=
    fun k c _ x hx hxc => by_contra fun hk => mem_iInter₂.1 hxc.2 k hk hx
  have hgenV : ∀ c : Fin (n + 1) → S, Injective c → (∀ i, c i ∈ P) → ∀ a : Fin (n + 1) → S,
      (∀ i, a i ∈ V (c i)) → ∀ f f' : ℂ → SymmetricProductSpace S (n + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) f →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) f' → (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) →
        f 0 = SymmetricProductSpace.mk a → ∀ z, f z = f 0 := fun c hc hcP a ha =>
    hgen (Φ ∘ c) (Φ.injective.comp hc) (fun i => hPW _ (hcP i)) a fun i => (ha i).1
  obtain ⟨ε₀, hε₀, hnear⟩ := F.exists_crossings_subset
    (isOpen_biUnion fun c (_ : c ∈ P) => hVo c)
    (fun x hx => mem_iUnion₂.2 ⟨x, hx, hWP _ (hPW x hx),
      mem_iInter₂.2 fun k hk => hk⟩)
  obtain ⟨ε₁, hε₁, hcore⟩ := H.exists_isDualCore h hφ
  -- the basepoint
  have hlev (x : S) : (Diag.level C ∘ Φ) x ∈ tunnelExterior T₂ φ :=
    (h.mem_exterior_iff (Φ x) 0).2 le_rfl
  obtain ⟨Ψ, hbase, hΨT, hΨ⟩ := exists_diffeomorph_apply_eq hT
    (disjoint_right.1 hext (hlev F.base)) hy
  have hΨK (a : ℝ) : Ψ (K 0 a) = K 0 a :=
    hΨT _ (T.core 0 a ▸ T.apply_mem_closedTube_iff.2 (by simp))
  obtain ⟨Ψ₀, hΨ₀, e₀⟩ := hΨ X₀.carrier F₀
  obtain ⟨Ψ₁, hΨ₁, e₁⟩ := hΨ X₁.carrier F₁
  obtain ⟨Ψ₂, hΨ₂, e₂⟩ := hΨ X₂.carrier F₂
  set B : Set Y := Ψ '' tunnelExterior T₂ φ with hB
  have hBT : Disjoint T.closedTube B := by
    rw [disjoint_left]
    rintro _ hx ⟨z, hz, rfl⟩
    exact disjoint_right.1 hext hz (Ψ.injective (hΨT _ hx) ▸ hx)
  have hBc : closure Bᶜ = Ψ '' tunnelBody T₂ φ := by
    have h1 : Bᶜ = Ψ '' interior (tunnelBody T₂ φ) := by
      rw [← compl_compl (interior _), ← closure_compl]
      exact (image_compl_eq (f := Ψ) Ψ.bijective).symm
    rw [h1, ← closure_interior_tunnelBody hφ]
    exact (Ψ.toHomeomorph.image_closure _).symm.trans
      (congrArg (Ψ '' closure ·) (by rw [closure_interior_tunnelBody hφ]))
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, n, F, hS, fun χ hχ hχ0 => F'.coarse_eq_zero_transport e hpos
      (fun ψ hψ hψ0 => F'.coarse_eq_zero hfing hU hψ hψ0) hχ hχ0,
    Ψ ∘ (Diag.level C ∘ Φ), B, fun x => disjoint_right.1 hBT (mem_image_of_mem Ψ (hlev x)), hBT,
    ⟨a₀, fun p => Ψ (T₂ 0 (a₀ - 2 * Real.pi * p.2, p.1 * Circle.exp θ₀)), ?_, fun r s => ?_,
      fun s => ⟨?_, ?_⟩⟩, min ε₀ ε₁, lt_min hε₀ hε₁, ?_⟩
  · exact Ψ.continuous.comp ((T₂.continuous 0).comp (by fun_prop))
  · refine congrArg Ψ ((T₂.periodic 0 _ _).symm.trans (congrArg (T₂ 0) (Prod.ext ?_ rfl)))
    show a₀ - 2 * Real.pi * (s + 1) + 2 * Real.pi = a₀ - 2 * Real.pi * s
    ring
  · simp only [Complex.ofReal_zero, zero_mul]
    exact (congrArg Ψ (T₂.core 0 _)).trans (hΨK _)
  · refine congrArg Ψ (Eq.trans ?_ (H.level_torus (0, s) (mem_cross.2
      (Or.inl ⟨0, by simpa using H.pos⟩))).symm)
    simp [torusPlane, torusCoord]
  intro Q K' circ lo hi ch q ε hε hε' hs hlt
  refine ⟨?_, ?_⟩
  · have := (hcore ε hε (hlt.trans_le (min_le_right _ _))).image Ψ.toHomeomorph
    rw [hBc]
    exact (congrArg (TurnedTwoHandleTriple.IsDualCore _ _) ((range_comp Ψ _).symm.trans
      (congrArg range (funext hΨK)))).mp this
  obtain ⟨hc, d₀, d₁, d₂⟩ := H.complexDiagrams h hφ hH hoS hΦ hFr hαD' (F₀.scale two_pos)
    (F₁.scale two_pos) (F₂.scale two_pos) hs
  rw [Filling.extend_scale] at d₀ d₁ d₂
  refine ⟨hc, fun Δ hadm => ?_⟩
  have hsph : ∀ B : Fin (n + 1) → Circle → S, circleSet B ⊆ circleSet F.meridianSystem ∪
      circleSet (F.middleSystem hε hε') ∪ circleSet (F.longitudeSystem ε) →
      ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ B) → ∀ z, u z = u 0 := fun B hB =>
    sphere_eq_const_of_near F.lower_disjoint hown
      (fun x hx => hnear ε hε hε' (hlt.trans_le (min_le_left _ _)) ⟨hx.1, hB hx.2⟩) hgenV
  have hadm' : ∀ j (hj : (0 : Fin 4) ≠ j), IsAdmissibleDiagram (univ : Set S)
      ((F.quadruple hs hS hc).curve 0) ((F.quadruple hs hS hc).curve j) {F.base} := fun j hj => by
    have := hadm.pair hj
    rwa [show ({F.base} : Set S) = range (fun _ : Fin 1 => F.base) from range_const.symm]
  refine
    ⟨{ inclusion := F₀.extend ∘ Ψ ∘ (Diag.level C ∘ Φ)
       lowerBody := Ψ₀ '' (F₀.scale two_pos).lowerBody φ
       upperBody := Ψ₀ '' (F₀.scale two_pos).upperBody φ
       isDiagram := isComplexHeegaardDiagram_of_comp d₀ Ψ₀ hΨ₀ fun x => e₀ _ (h.mem_complement _)
       sphere_eq_const := hsph F.meridianSystem
        (subset_union_left.trans subset_union_left)
       inclusion_basepoint := (congrArg F₀.extend hbase).trans h₀
       isAdmissible := hadm' 1 (by decide) },
     { inclusion := F₁.extend ∘ Ψ ∘ (Diag.level C ∘ Φ)
       lowerBody := Ψ₁ '' (F₁.scale two_pos).lowerBody φ
       upperBody := Ψ₁ '' (F₁.scale two_pos).upperBody φ
       isDiagram := isComplexHeegaardDiagram_of_comp d₁ Ψ₁ hΨ₁ fun x => e₁ _ (h.mem_complement _)
       sphere_eq_const := hsph (F.middleSystem hε hε')
        (subset_union_right.trans subset_union_left)
       inclusion_basepoint := (congrArg F₁.extend hbase).trans h₁
       isAdmissible := hadm' 2 (by decide) },
     { inclusion := F₂.extend ∘ Ψ ∘ (Diag.level C ∘ Φ)
       lowerBody := Ψ₂ '' (F₂.scale two_pos).lowerBody φ
       upperBody := Ψ₂ '' (F₂.scale two_pos).upperBody φ
       isDiagram := isComplexHeegaardDiagram_of_comp d₂ Ψ₂ hΨ₂ fun x => e₂ _ (h.mem_complement _)
       sphere_eq_const := hsph (F.longitudeSystem ε) subset_union_right
       inclusion_basepoint := (congrArg F₂.extend hbase).trans h₂
       isAdmissible := hadm' 3 (by decide) }, rfl, rfl, rfl, ?_, ?_, ?_⟩
  exacts [image_lowerBody_scale F₀ e₀, image_lowerBody_scale F₁ e₁, image_lowerBody_scale F₂ e₂]

end FloerAnalysis.TwoHandle

end
