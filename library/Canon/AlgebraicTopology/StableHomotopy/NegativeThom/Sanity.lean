import Canon.AlgebraicTopology.StableHomotopy.NegativeThom
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannOrthogonal.Sanity
import Canon.Lemmas.RelativeCohomology.MoebiusBundle
import Canon.Topology.VectorBundle.Framing.Sanity

/-!
# Tests for the Thom spectrum of the negative of a vector bundle

The points of the `q`-th space of `X^{-V}` are the base point and the classes `[x, ψ, v]` of a
point `x` of the base, a linear injection `ψ` of the fibre at `x` in `ℝ^q` and a vector `v` of
length at most one orthogonal to the image of `ψ`, those of length one being collapsed. The examples are the rank zero, where the zeroth space is
the base with a point added and, over a point, the spectrum is the sphere spectrum; a line over a
point, whose second space is connected off the base point; and the Möbius bundle, whose first
space is connected off the base point, which tells it from the trivial line over the circle.
-/

namespace Bundle.negThomSpectrum.Sanity

open Bundle Matrix StiefelThom MulOpposite CategoryTheory
open scoped unitInterval

section General

variable {X : Type} [TopologicalSpace X] {n q : ℕ} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : X → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (h : Module.finrank ℝ F = n)

/-- The class in the `q`-th space of a point of the disc bundle. -/
noncomputable abbrev point (x : Disc (Bundle.frameBundle F E h).E true q 0 n) :
    (Bundle.negThomSpectrum F E h).space q :=
  Space.mk (MonoidHom.id (orthogonalGroup (Fin n) ℝ)) x

/-- The point of the frame bundle given by a point of the base and a basis of the fibre over it. -/
def frameAt (b : X) (f : (Fin n → ℝ) ≃ₗ[ℝ] E b) : (Bundle.frameBundle F E h).E :=
  (⟨b, f⟩ : TotalSpace (GL (Fin n) ℝ) (Bundle.FrameBundle.Frame n E))

/-- Every point of the frame bundle is a basis of a fibre. -/
theorem exists_frameAt (p : (Bundle.frameBundle F E h).E) : ∃ b f, p = frameAt h b f :=
  ⟨p.1, p.2, rfl⟩

/-- The linear map of a fibre to `ℝ^q` that a point of the disc bundle stands for: it takes the
basis of the point to its frame. -/
noncomputable def embedding (x : Disc (Bundle.frameBundle F E h).E true q 0 n) :
    Σ b : X, E b →ₗ[ℝ] (Fin q ⊕ Fin 0 → ℝ) :=
  ⟨x.1.1.1, (Matrix.mulVecLin x.1.2.1).comp x.1.1.2.symm.toLinearMap⟩

/-- The action on bases: the basis `g • (b, f)` is `(b, f ∘ g⁻¹)`. -/
theorem smul_frame_apply (g : orthogonalGroup (Fin n) ℝ) (b : X) (f : (Fin n → ℝ) ≃ₗ[ℝ] E b) :
    ∃ f' : (Fin n → ℝ) ≃ₗ[ℝ] E b,
      g • frameAt h b f = frameAt h b f' ∧
        ∀ v, f' v = f ((g⁻¹ : orthogonalGroup (Fin n) ℝ).1 *ᵥ v) :=
  ⟨_, rfl, fun _ => rfl⟩

/-- Points in one orbit stand for the same linear map. -/
theorem embedding_smul (g : orthogonalGroup (Fin n) ℝ)
    (x : Disc (Bundle.frameBundle F E h).E true q 0 n) :
    embedding h (Disc.smul (MonoidHom.id _) g x) = embedding h x := by
  obtain ⟨⟨p, A, v⟩, hx⟩ := x
  obtain ⟨b, f, rfl⟩ := exists_frameAt h p
  obtain ⟨f', hf', hap⟩ := smul_frame_apply h g b f
  have hs : ∀ w : E b, f'.symm w = g.1 *ᵥ f.symm w := fun w => by
    refine f'.injective ?_
    rw [f'.apply_symm_apply, hap, Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, Matrix.one_mulVec, f.apply_symm_apply]
  refine (congrArg (fun p : (Bundle.frameBundle F E h).E =>
    (⟨p.1, (Matrix.mulVecLin (A * (g⁻¹ : orthogonalGroup (Fin n) ℝ).1)).comp p.2.symm.toLinearMap⟩ :
      Σ b : X, E b →ₗ[ℝ] (Fin q ⊕ Fin 0 → ℝ))) hf').trans ?_
  refine congrArg (Sigma.mk b) (LinearMap.ext fun (w : E b) => ?_)
  change (A * (g⁻¹ : orthogonalGroup (Fin n) ℝ).1) *ᵥ f'.symm w = A *ᵥ f.symm w
  rw [hs, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
    Submonoid.coe_one, Matrix.mul_one]

/-- The points of the disc bundle that stand for the same linear map and have the same vector
form one orbit. -/
theorem exists_smul_eq {x y : Disc (Bundle.frameBundle F E h).E true q 0 n}
    (he : embedding h x = embedding h y) (hv : x.1.2.2 = y.1.2.2) :
    ∃ g : orthogonalGroup (Fin n) ℝ, Disc.smul (MonoidHom.id _) g x = y := by
  obtain ⟨⟨p, A, v⟩, hA, hx⟩ := x
  obtain ⟨⟨p', B, w⟩, hB, hy⟩ := y
  obtain ⟨b, f, rfl⟩ := exists_frameAt h p
  obtain ⟨c, f', rfl⟩ := exists_frameAt h p'
  obtain rfl : b = c := congrArg Sigma.fst he
  have he' : ∀ u : E b, A *ᵥ f.symm u = B *ᵥ f'.symm u := fun u =>
    LinearMap.congr_fun (eq_of_heq (Sigma.mk.inj he).2) u
  change v = w at hv
  change Aᵀ * A = 1 at hA
  change Bᵀ * B = 1 at hB
  subst hv
  have hu : ∀ u, (Bᵀ * A) *ᵥ u = f'.symm (f u) := fun u => by
    rw [← Matrix.mulVec_mulVec, ← f.symm_apply_apply u, he', Matrix.mulVec_mulVec, hB,
      Matrix.one_mulVec, f.apply_symm_apply]
  have hBR : B * (Bᵀ * A) = A := by
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hu]
    exact (he' (f u)).symm.trans (by rw [f.symm_apply_apply])
  have hR : (Bᵀ * A)ᵀ * (Bᵀ * A) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hBR, hA]
  let g : orthogonalGroup (Fin n) ℝ := ⟨Bᵀ * A, (mem_orthogonalGroup_iff' (Fin n) ℝ).2 hR⟩
  refine ⟨g, Subtype.ext ((disc_smul_val _ g _).trans ?_)⟩
  obtain ⟨f'', hf'', hap⟩ := smul_frame_apply h g b f
  have hff : f'' = f' := by
    refine LinearEquiv.ext fun u => ?_
    rw [hap, ← f'.apply_symm_apply (f _), ← hu, Matrix.mulVec_mulVec]
    change f' ((g * g⁻¹ : orthogonalGroup (Fin n) ℝ).1 *ᵥ u) = _
    rw [mul_inv_cancel, Submonoid.coe_one, Matrix.one_mulVec]
  refine Prod.ext (hf''.trans (by rw [hff])) (Prod.ext ?_ rfl)
  change A * (g⁻¹ : orthogonalGroup (Fin n) ℝ).1 = B
  conv_lhs => rw [← hBR]
  change B * g.1 * (g⁻¹ : orthogonalGroup (Fin n) ℝ).1 = B
  rw [Matrix.mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, Matrix.mul_one]

/-- Every point is the base point or the class of a point of the disc bundle. -/
theorem eq_base_or_eq_point (z : (Bundle.negThomSpectrum F E h).space q) :
    z = (Bundle.negThomSpectrum F E h).base q ∨ ∃ x, z = point h x :=
  space_eq_base_or_eq_mk _ z

/-- A class is the base point exactly when its vector has length one. -/
theorem point_eq_base_iff (x : Disc (Bundle.frameBundle F E h).E true q 0 n) :
    point h x = (Bundle.negThomSpectrum F E h).base q ↔ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 :=
  space_mk_eq_base_iff _ x

/-- Two classes agree exactly when both vectors have length one or they have the same base point,
the same linear map to `ℝ^q` and the same vector: no choice of basis is left. -/
theorem point_eq_point_iff (x y : Disc (Bundle.frameBundle F E h).E true q 0 n) :
    point h x = point h y ↔ (x.1.2.2 ⬝ᵥ x.1.2.2 = 1 ∧ y.1.2.2 ⬝ᵥ y.1.2.2 = 1) ∨
      (embedding h x = embedding h y ∧ x.1.2.2 = y.1.2.2) := by
  refine (space_mk_eq_mk_iff _ x y).trans (or_congr_right ⟨?_, fun e => exists_smul_eq h e.1 e.2⟩)
  rintro ⟨g, rfl⟩
  exact ⟨(embedding_smul h g x).symm, by rw [disc_smul_val]⟩

/-- The `q`-th space is the Thom space of the complement of the pullback of `V` to the space of
linear injections of its fibres in `ℝ^q`: a point `b`, an injection `ψ` and a vector of length at
most one orthogonal to its image give exactly one point. -/
theorem existsUnique_point (b : X) (ψ : E b →ₗ[ℝ] (Fin q ⊕ Fin 0 → ℝ))
    (hψ : Function.Injective ψ) (v : Fin q ⊕ Fin 0 → ℝ) (hv : ∀ u, ψ u ⬝ᵥ v = 0)
    (h1 : v ⬝ᵥ v ≤ 1) :
    ∃! z, ∃ x, z = point h x ∧ embedding h x = ⟨b, ψ⟩ ∧ x.1.2.2 = v := by
  let f₀ : (Fin n → ℝ) ≃ₗ[ℝ] E b :=
    Bundle.FrameBundle.Frame.default (Bundle.FrameBundle.modelEquiv F h) E b
  have hd : Module.finrank ℝ (LinearMap.range ψ) = n := by
    rw [LinearMap.finrank_range_of_inj hψ, ← f₀.finrank_eq, Module.finrank_fin_fun]
  obtain ⟨A, hA, hAψ⟩ := exists_frame_of_finrank (LinearMap.range ψ) hd
  have hAi : Function.Injective (Matrix.mulVecLin A) := fun u u' e => by
    have e' := congrArg (fun w => Aᵀ *ᵥ w) e
    simpa [Matrix.mulVec_mulVec, hA] using e'
  let f : (Fin n → ℝ) ≃ₗ[ℝ] E b :=
    ((LinearEquiv.ofInjective _ hAi).trans (LinearEquiv.ofEq _ _ hAψ)).trans
      (LinearEquiv.ofInjective ψ hψ).symm
  have hf : ∀ u, ψ (f u) = A *ᵥ u := fun u =>
    congrArg Subtype.val ((LinearEquiv.ofInjective ψ hψ).apply_symm_apply
      (((LinearEquiv.ofInjective _ hAi).trans (LinearEquiv.ofEq _ _ hAψ)) u))
  have hAv : Aᵀ *ᵥ v = 0 := by
    funext j
    have e := hv (f (Pi.single j 1))
    rw [hf, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at e
    simpa using e
  let x₀ : Disc (Bundle.frameBundle F E h).E true q 0 n :=
    ⟨(frameAt h b f, A, v), hA, fun _ => hAv, h1⟩
  have hx₀ : embedding h x₀ = ⟨b, ψ⟩ := congrArg (Sigma.mk b) (LinearMap.ext fun (u : E b) => by
    change A *ᵥ f.symm u = ψ u
    rw [← hf, f.apply_symm_apply])
  refine ⟨point h x₀, ⟨x₀, rfl, hx₀, rfl⟩, ?_⟩
  rintro z ⟨x, rfl, hxe, hxv⟩
  exact (point_eq_point_iff h x x₀).2 (Or.inr ⟨hxe.trans hx₀.symm, hxv⟩)

/-- Conversely the linear map of a point is injective and its vector is orthogonal to the
image. -/
theorem embedding_injective_and_orthogonal (x : Disc (Bundle.frameBundle F E h).E true q 0 n) :
    Function.Injective (embedding h x).2 ∧ ∀ u, (embedding h x).2 u ⬝ᵥ x.1.2.2 = 0 := by
  obtain ⟨⟨p, A, v⟩, hA, hv, h1⟩ := x
  obtain ⟨b, f, rfl⟩ := exists_frameAt h p
  change Aᵀ * A = 1 at hA
  constructor
  · intro u u' e
    have e' : Aᵀ *ᵥ (A *ᵥ f.symm u) = Aᵀ *ᵥ (A *ᵥ f.symm u') := congrArg (fun w => Aᵀ *ᵥ w) e
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec,
      Matrix.one_mulVec] at e'
    exact f.symm.injective e'
  · intro u
    change A *ᵥ f.symm u ⬝ᵥ v = 0
    have e : Aᵀ *ᵥ v = 0 := hv rfl
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, e, zero_dotProduct]

/-- The complement over the `q`-th space has rank `q - n`. -/
theorem finrank_complement (x : Disc (Bundle.frameBundle F E h).E true q 0 n) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin x.1.2.1ᵀ)) + n = q := by
  have e := finrank_ker_transpose_add (show x.1.2.1ᵀ * x.1.2.1 = 1 from x.2.1)
  rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_zero] at e

/-- Below the rank the spaces of `X^{-V}` are points: it is desuspended `n` times. -/
theorem subsingleton_space (hq : q < n) :
    Subsingleton ((Bundle.negThomSpectrum F E h).space q) := by
  have key : ∀ z : (Bundle.negThomSpectrum F E h).space q,
      z = (Bundle.negThomSpectrum F E h).base q := fun z =>
    (eq_base_or_eq_point h z).elim id fun ⟨x, _⟩ => by
      have e := finrank_complement h x
      omega
  exact ⟨fun z z' => (key z).trans (key z').symm⟩

/-- At the rank of the bundle there is a point other than the base point over each point of the
base. -/
theorem exists_space_rank_ne_base [Nonempty X] :
    ∃ z, z ≠ (Bundle.negThomSpectrum F E h).base n := by
  obtain ⟨b⟩ := ‹Nonempty X›
  let A : Matrix (Fin n ⊕ Fin 0) (Fin n) ℝ := Matrix.of fun i j => if i = Sum.inl j then 1 else 0
  have hA : Aᵀ * A = 1 := by
    ext j j'
    simp [A, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  refine ⟨point h ⟨(frameAt h b (Bundle.FrameBundle.Frame.default (Bundle.FrameBundle.modelEquiv F h) E b),
    A, 0), hA, fun _ => Matrix.mulVec_zero _, by simp⟩, fun e => ?_⟩
  simpa using (point_eq_base_iff h _).1 e

/-- Without points in the base every space is a point. -/
theorem subsingleton_space_of_isEmpty [IsEmpty X] :
    Subsingleton ((Bundle.negThomSpectrum F E h).space q) := by
  have key : ∀ z : (Bundle.negThomSpectrum F E h).space q,
      z = (Bundle.negThomSpectrum F E h).base q := fun z =>
    (eq_base_or_eq_point h z).elim id fun ⟨x, _⟩ => isEmptyElim x.1.1.1
  exact ⟨fun z z' => (key z).trans (key z').symm⟩

/-- At the rank of the bundle the complement is zero, so that the base point is isolated. -/
theorem isOpen_singleton_base_rank :
    IsOpen ({(Bundle.negThomSpectrum F E h).base n} :
      Set ((Bundle.negThomSpectrum F E h).space n)) := by
  refine (isOpen_space_iff (MonoidHom.id (orthogonalGroup (Fin n) ℝ)) _).2 ?_
  convert isOpen_empty
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h1 := (space_mk_eq_base_iff _ x).1 hx
  rw [eq_zero_of_frame_of_card_eq x.2.1
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_zero]) (x.2.2.1 rfl)] at h1
  simp at h1

/-- A structure map takes a point to the base point only at the ends of the suspension coordinate
and on the base point. -/
theorem structMap_eq_base_iff (t : I) (z : (Bundle.negThomSpectrum F E h).space q) :
    (Bundle.negThomSpectrum F E h).structMap q (t, z) =
        (Bundle.negThomSpectrum F E h).base (q + 1) ↔
      t = 0 ∨ t = 1 ∨ z = (Bundle.negThomSpectrum F E h).base q :=
  structFun_eq_base_iff _ t z

/-- The structure maps keep the base point and follow the injection by `ℝ^q ⊂ ℝ^{q+1}`; the new
coordinate is the suspension coordinate along the trivial line added to the complement. -/
theorem structMap_point (t : I) (x : Disc (Bundle.frameBundle F E h).E true q 0 n) :
    ∃ y, (Bundle.negThomSpectrum F E h).structMap q (t, point h x) = point h y ∧
      y.1.1 = x.1.1 ∧ y.1.2.1 = snocRow x.1.2.1 ∧
      y.1.2.2 = snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) :=
  ⟨Disc.raise t x, rfl, rfl, rfl, rfl⟩

/-- The map to `MTO(n)`, the case of the universal bundle, that forgets the point of the base and
keeps the plane of the injection. -/
noncomputable def toMadsenTillmannOrthogonal :
    Bundle.negThomSpectrum F E h ⟶ SequentialSpectrum.madsenTillmannOrthogonal n :=
  spectrumMap (φ := MonoidHom.id _) (fun _ => rfl) (f := fun _ => ()) (fun _ _ => rfl)
    continuous_const true

/-- On points the map to `MTO(n)` is `[b, ψ, v] ↦ [ψ(E b), v]`. -/
theorem toMadsenTillmannOrthogonal_point (x : Disc (Bundle.frameBundle F E h).E true q 0 n) :
    ∃ y : Disc Unit true q 0 n,
      (toMadsenTillmannOrthogonal h).app q (point h x) = Space.mk (MonoidHom.id _) y ∧
        LinearMap.range (Matrix.mulVecLin y.1.2.1) = LinearMap.range (embedding h x).2 ∧
        y.1.2.2 = x.1.2.2 := by
  refine ⟨Disc.map (fun _ => ()) x, rfl, ?_, rfl⟩
  obtain ⟨⟨p, A, v⟩, hx⟩ := x
  obtain ⟨b, f, rfl⟩ := exists_frameAt h p
  exact (LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range f.symm)).symm

end General

section Paths

variable {X : Type} [TopologicalSpace X] {n q : ℕ} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : X → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (h : Module.finrank ℝ F = n)

/-- A path of points of the disc bundle with vectors shorter than one gives a path that avoids
the base point. -/
theorem joinedIn_point {γ : ℝ → Disc (Bundle.frameBundle F E h).E true q 0 n}
    (hγ : ContinuousOn γ (Set.Icc 0 1))
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1.2.2 ⬝ᵥ (γ t).1.2.2 ≠ 1) :
    JoinedIn {z | z ≠ (Bundle.negThomSpectrum F E h).base q} (point h (γ 0)) (point h (γ 1)) :=
  JoinedIn.ofLine ((continuous_space_mk _).comp_continuousOn hγ) rfl rfl
    (by
      rintro z ⟨t, ht, rfl⟩
      exact fun e => h1 t ht ((point_eq_base_iff h _).1 e))

/-- A point off the base point is joined to the point with the same injection and no vector. -/
theorem joinedIn_zero_vector (x : Disc (Bundle.frameBundle F E h).E true q 0 n)
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) :
    ∃ y, y.1.1 = x.1.1 ∧ y.1.2.1 = x.1.2.1 ∧ y.1.2.2 = 0 ∧
      JoinedIn {z | z ≠ (Bundle.negThomSpectrum F E h).base q} (point h x) (point h y) := by
  obtain ⟨⟨p, A, v⟩, hA, hv, h1⟩ := x
  change v ⬝ᵥ v ≤ 1 at h1
  change v ⬝ᵥ v ≠ 1 at hx
  have hv0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  let s : ℝ → ℝ := fun t => max 0 (min 1 (1 - t))
  have hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlen : ∀ t, (s t • v) ⬝ᵥ (s t • v) ≤ v ⬝ᵥ v := fun t => by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left hv0 (mul_le_one₀ (hs t).2 (hs t).1 (hs t).2)
  let γ : ℝ → Disc (Bundle.frameBundle F E h).E true q 0 n := fun t =>
    ⟨(p, A, s t • v), hA, fun hc => by
      change Aᵀ *ᵥ (s t • v) = 0
      rw [Matrix.mulVec_smul, hv hc, smul_zero], (hlen t).trans h1⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (continuous_const.prodMk (continuous_const.prodMk ?_)) _
    fun_prop
  refine ⟨γ 1, rfl, rfl, by simp [γ, s], ?_⟩
  have e : γ 0 = ⟨(p, A, v), hA, hv, h1⟩ := Subtype.ext (by simp [γ, s])
  exact e ▸ joinedIn_point h hγ.continuousOn fun t _ =>
    ((hlen t).trans_lt (lt_of_le_of_ne h1 hx)).ne

end Paths

section RankZero

variable {X : Type} [TopologicalSpace X] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : X → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (h : Module.finrank ℝ F = 0)

/-- For a bundle of rank zero the spectrum starts with the base with a point added, as the
suspension spectrum of the base does. -/
theorem exists_homeomorph_space_zero :
    ∃ Φ : (Bundle.negThomSpectrum F E h).space 0 ≃ₜ X ⊕ Unit,
      Φ ((Bundle.negThomSpectrum F E h).base 0) = Sum.inr () := by
  let P := (Bundle.frameBundle F E h).E
  have hne : ∀ x : Disc P true 0 0 0, x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1 := fun x => by
    rw [Subsingleton.elim x.1.2.2 0]
    simp
  let sec : X → P := fun b =>
    frameAt h b (Bundle.FrameBundle.Frame.default (Bundle.FrameBundle.modelEquiv F h) E b)
  have hsec : Continuous sec :=
    (Bundle.Framing.Sanity.continuous_iff_frameVectors F E h sec).2
      ⟨continuous_id, fun i => i.elim0⟩
  have hproj : Continuous (Bundle.frameBundle F E h).proj :=
    ((Bundle.Framing.Sanity.continuous_iff_frameVectors F E h id).1 continuous_id).1
  let fwd : (Bundle.negThomSpectrum F E h).space 0 → X ⊕ Unit :=
    Quotient.lift (Sum.map (fun x => (Bundle.frameBundle F E h).proj x.1.1) id) (by
      rintro a b (⟨ha, hb⟩ | ⟨g, rfl⟩)
      · rcases a with x | u
        · exact absurd ha (hne x)
        · rcases b with y | w
          · exact absurd hb (hne y)
          · rfl
      · rcases a with x | u
        · exact congrArg Sum.inl ((Bundle.frameBundle F E h).proj_smul _ _).symm
        · rfl)
  let bwd : X ⊕ Unit → (Bundle.negThomSpectrum F E h).space 0 :=
    Sum.elim (fun b => point h ⟨(sec b, 0, 0), by ext i; exact i.elim0,
      fun _ => Matrix.mulVec_zero _, by simp⟩) fun _ => (Bundle.negThomSpectrum F E h).base 0
  have hl : ∀ z, bwd (fwd z) = z := fun z => by
    rcases eq_base_or_eq_point h z with rfl | ⟨x, rfl⟩
    · rfl
    · refine (point_eq_point_iff h _ x).2 (Or.inr ⟨?_, Subsingleton.elim _ _⟩)
      obtain ⟨⟨p, A, v⟩, hx⟩ := x
      obtain ⟨b, f, rfl⟩ := exists_frameAt h p
      exact congrArg (Sigma.mk b) (LinearMap.ext fun _ => Subsingleton.elim _ _)
  refine ⟨⟨⟨fwd, bwd, hl, fun a => by rcases a with b | u <;> rfl⟩, ?_, ?_⟩, rfl⟩
  · exact continuous_quot_lift _ ((hproj.comp (continuous_fst.comp continuous_subtype_val)).sumMap
      continuous_id)
  · exact continuous_sum_dom.2 ⟨(continuous_space_mk _).comp
      (Continuous.subtype_mk (hsec.prodMk continuous_const) _), continuous_const⟩

end RankZero

section Point

/-- The rank of the trivial bundle with fibre `ℝ^n`. -/
theorem finrank_model (n : ℕ) : Module.finrank ℝ (Fin n → ℝ) = n :=
  Module.finrank_fin_fun ℝ

/-- The spectrum of the negative of the bundle of rank zero over a point. -/
noncomputable abbrev pointZero : SequentialSpectrum.{0} :=
  Bundle.negThomSpectrum (Fin 0 → ℝ) (Bundle.Trivial Unit (Fin 0 → ℝ)) (finrank_model 0)

/-- The negative of the bundle of rank zero over a point gives the sphere spectrum. -/
theorem nonempty_iso_pointZero :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj pointZero ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) := by
  let h := finrank_model 0
  let P := (Bundle.frameBundle (Fin 0 → ℝ) (Bundle.Trivial Unit (Fin 0 → ℝ)) h).E
  have hP : Subsingleton P := ⟨fun p p' => by
    obtain ⟨b, f, rfl⟩ := exists_frameAt h p
    obtain ⟨b', f', rfl⟩ := exists_frameAt h p'
    exact congrArg (frameAt h b) (LinearEquiv.ext fun _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _)⟩
  let p₀ : P := frameAt h () (LinearEquiv.refl ℝ (Fin 0 → ℝ))
  let to' : pointZero ⟶ SequentialSpectrum.madsenTillmannOrthogonal 0 :=
    toMadsenTillmannOrthogonal h
  let back : SequentialSpectrum.madsenTillmannOrthogonal 0 ⟶ pointZero :=
    spectrumMap (φ := MonoidHom.id _) (fun _ => rfl) (f := fun _ => p₀)
      (fun _ _ => @Subsingleton.elim P hP _ _) continuous_const true
  let e : pointZero ≅ SequentialSpectrum.madsenTillmannOrthogonal 0 :=
    { hom := to'
      inv := back
      hom_inv_id := SequentialSpectrum.Hom.ext (funext fun q => ContinuousMap.ext fun z => by
        induction z using Quotient.inductionOn with
        | _ a =>
          rcases a with x | u
          · exact congrArg (Space.mk _)
              (Subtype.ext (Prod.ext (@Subsingleton.elim P hP _ _) rfl))
          · rfl)
      inv_hom_id := SequentialSpectrum.Hom.ext (funext fun q => ContinuousMap.ext fun z => by
        induction z using Quotient.inductionOn with
        | _ a =>
          rcases a with x | u
          · rfl
          · rfl) }
  exact nonempty_iso_madsenTillmannOrthogonal_zero.map
    fun i => SequentialSpectrum.toHomotopyCategory.mapIso e ≪≫ i

/-- The group `π_0` of the negative of the bundle of rank zero over a point is not trivial. -/
theorem nontrivial_homotopyGroup_pointZero : Nontrivial (pointZero.homotopyGroup 0) := by
  obtain ⟨e⟩ := nonempty_iso_pointZero
  obtain ⟨e'⟩ := nonempty_iso_madsenTillmannOrthogonal_zero
  have := nontrivial_homotopyGroup_zero_madsenTillmannOrthogonal_zero
  exact (SequentialSpectrum.homotopyGroupMulEquivOfIso (e ≪≫ e'.symm) 0).toEquiv.nontrivial

end Point

section Lines

variable {X : Type} [TopologicalSpace X]

/-- A line of `ℝ¹` with a chosen non-zero vector: the basis `a` of `ℝ¹`. -/
noncomputable def scalarFrame (a : ℝ) (ha : a ≠ 0) : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) :=
  LinearEquiv.smulOfUnit (Units.mk0 a ha)

/-- The trivial line over `X`. -/
noncomputable abbrev trivialLine (X : Type) [TopologicalSpace X] : SequentialSpectrum.{0} :=
  Bundle.negThomSpectrum (Fin 1 → ℝ) (Bundle.Trivial X (Fin 1 → ℝ)) (finrank_model 1)

/-- The frame bundle of the trivial line. -/
abbrev LineFrames (X : Type) [TopologicalSpace X] : Type :=
  (Bundle.frameBundle (Fin 1 → ℝ) (Bundle.Trivial X (Fin 1 → ℝ)) (finrank_model 1)).E

/-- The coordinate of the vector of a basis of the trivial line. -/
noncomputable def lineCoord (p : LineFrames X) : ℝ :=
  (p.2 (Pi.single 0 1) : Fin 1 → ℝ) 0

/-- The coordinate of a basis of the trivial line depends continuously on it. -/
theorem continuous_lineCoord : Continuous (lineCoord : LineFrames X → ℝ) :=
  (continuous_apply 0).comp (continuous_snd.comp
    ((Bundle.Trivial.homeomorphProd X (Fin 1 → ℝ)).continuous.comp
      (((Bundle.Framing.Sanity.continuous_iff_frameVectors (Fin 1 → ℝ)
        (Bundle.Trivial X (Fin 1 → ℝ)) (finrank_model 1) id).1 continuous_id).2 0)))

/-- A vector of `ℝ¹` is its coordinate times the standard one. -/
theorem eq_smul_single (v : Fin 1 → ℝ) : v = v 0 • Pi.single 0 1 := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- An element of `O(1)` has square one. -/
theorem orthogonal_one_sq (g : orthogonalGroup (Fin 1) ℝ) : g.1 0 0 * g.1 0 0 = 1 := by
  have e := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin 1) ℝ).1 g.2) 0) 0
  simpa [Matrix.mul_apply] using e

/-- The action of `O(1)` multiplies the coordinate of a basis by the entry of the matrix. -/
theorem lineCoord_smul (g : orthogonalGroup (Fin 1) ℝ) (p : LineFrames X) :
    lineCoord (g • p) = (g⁻¹ : orthogonalGroup (Fin 1) ℝ).1 0 0 * lineCoord p := by
  have e : (g⁻¹ : orthogonalGroup (Fin 1) ℝ).1 *ᵥ (Pi.single 0 1 : Fin 1 → ℝ) =
      (g⁻¹ : orthogonalGroup (Fin 1) ℝ).1 0 0 • Pi.single 0 1 :=
    (eq_smul_single _).trans (by simp)
  change (p.2 ((g⁻¹ : orthogonalGroup (Fin 1) ℝ).1 *ᵥ Pi.single 0 1) : Fin 1 → ℝ) 0 = _
  rw [e, map_smul]
  rfl

/-- The first space of the negative of the trivial line over a non-empty base has two points off
the base point that no path off the base point joins: the two signs of an injection `ℝ → ℝ`. -/
theorem exists_not_joinedIn_trivialLine [Nonempty X] :
    ∃ z z' : (trivialLine X).space 1, z ≠ (trivialLine X).base 1 ∧ z' ≠ (trivialLine X).base 1 ∧
      ¬ JoinedIn {w | w ≠ (trivialLine X).base 1} z z' := by
  obtain ⟨b⟩ := ‹Nonempty X›
  let G : Disc (LineFrames X) true 1 0 1 → ℝ := fun x =>
    (1 - x.1.2.2 ⬝ᵥ x.1.2.2) * (x.1.2.1 (Sum.inl 0) 0 * lineCoord x.1.1)
  have hG : Continuous G := by
    have hval : Continuous fun x : Disc (LineFrames X) true 1 0 1 => x.1 := continuous_subtype_val
    refine Continuous.mul ?_ (Continuous.mul ?_ (continuous_lineCoord.comp hval.fst))
    · refine continuous_const.sub (continuous_finsetSum _ fun i _ => ?_)
      exact ((continuous_apply i).comp hval.snd.snd).mul ((continuous_apply i).comp hval.snd.snd)
    · exact (continuous_apply 0).comp ((continuous_apply
        (A := fun _ => Fin 1 → ℝ) (Sum.inl 0)).comp hval.snd.fst)
  let Ψ : (trivialLine X).space 1 → ℝ := Quotient.lift (Sum.elim G fun _ => 0) (by
    have key : ∀ a, IsCollapsed a → Sum.elim G (fun _ => (0 : ℝ)) a = 0 := by
      rintro (x | u) ha
      · have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := ha
        change (1 - x.1.2.2 ⬝ᵥ x.1.2.2) * _ = 0
        rw [hx, sub_self, zero_mul]
      · rfl
    rintro a a' (⟨ha, ha'⟩ | ⟨g, rfl⟩)
    · rw [key a ha, key a' ha']
    · rcases a with x | u
      · change G x = G (Disc.smul (MonoidHom.id _) g x)
        change (1 - x.1.2.2 ⬝ᵥ x.1.2.2) * (x.1.2.1 (Sum.inl 0) 0 * lineCoord x.1.1) =
          (1 - x.1.2.2 ⬝ᵥ x.1.2.2) * ((x.1.2.1 * (g⁻¹ : orthogonalGroup (Fin 1) ℝ).1) (Sum.inl 0) 0
            * lineCoord (g • x.1.1))
        rw [lineCoord_smul, Matrix.mul_apply, Fin.sum_univ_one]
        have e := orthogonal_one_sq g⁻¹
        linear_combination
          -((1 - x.1.2.2 ⬝ᵥ x.1.2.2) * x.1.2.1 (Sum.inl 0) 0 * lineCoord x.1.1) * e
      · rfl)
  have hΨ : Continuous Ψ := continuous_quot_lift _ (continuous_sum_dom.2 ⟨hG, continuous_const⟩)
  let A : ℝ → Matrix (Fin 1 ⊕ Fin 0) (Fin 1) ℝ := fun a => Matrix.of fun _ _ => a
  have hA : ∀ a : ℝ, a * a = 1 → (A a)ᵀ * A a = 1 := fun a ha => by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [A, Matrix.mul_apply, ha]
  let p₀ : LineFrames X := frameAt (finrank_model 1) b (LinearEquiv.refl ℝ (Fin 1 → ℝ))
  let x : ∀ a : ℝ, a * a = 1 → Disc (LineFrames X) true 1 0 1 := fun a ha =>
    ⟨(p₀, A a, 0), hA a ha, fun _ => Matrix.mulVec_zero _, by simp⟩
  have hval : ∀ a ha, Ψ (point (finrank_model 1) (x a ha)) = a := fun a ha => by
    change (1 - (0 : Fin 1 ⊕ Fin 0 → ℝ) ⬝ᵥ 0) * (a * (Pi.single 0 1 : Fin 1 → ℝ) 0) = a
    simp
  have hne : ∀ a ha, point (finrank_model 1) (x a ha) ≠ (trivialLine X).base 1 := fun a ha e => by
    simpa [x] using (point_eq_base_iff (finrank_model 1) _).1 e
  refine ⟨point (finrank_model 1) (x 1 (one_mul 1)), point (finrank_model 1) (x (-1) (by norm_num)),
    hne 1 (one_mul 1), hne (-1) (by norm_num), fun hj => ?_⟩
  let γ := hj.somePath
  have hc : Continuous fun t => Ψ (γ t) := hΨ.comp γ.continuous
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ Set.range fun t => Ψ (γ t) :=
    intermediate_value_univ (1 : unitInterval) 0 hc
      (by simp only [γ.source, γ.target, hval]; norm_num)
  have ht' : γ t ≠ (trivialLine X).base 1 := hj.somePath_mem t
  rcases eq_base_or_eq_point (finrank_model 1) (γ t) with e | ⟨y, e⟩
  · exact ht' e
  have hy : y.1.2.2 ⬝ᵥ y.1.2.2 ≠ 1 := fun e' =>
    ht' (e.trans ((point_eq_base_iff (finrank_model 1) y).2 e'))
  have h0 : (1 - y.1.2.2 ⬝ᵥ y.1.2.2) * (y.1.2.1 (Sum.inl 0) 0 * lineCoord y.1.1) = 0 := by
    have : Ψ (γ t) = G y := by rw [e]; rfl
    exact this.symm.trans ht
  rcases mul_eq_zero.1 h0 with e₁ | e₁
  · exact hy (by linarith)
  rcases mul_eq_zero.1 e₁ with e₂ | e₂
  · have e₃ := congrFun (congrFun (show y.1.2.1ᵀ * y.1.2.1 = 1 from y.2.1) 0) 0
    simp [Matrix.mul_apply, Fintype.sum_sum_type, e₂] at e₃
  · refine (one_ne_zero (α := ℝ)) ?_
    have e₄ : (y.1.1.2 (Pi.single 0 1) : Fin 1 → ℝ) = 0 :=
      (eq_smul_single _).trans (by
        change lineCoord y.1.1 • _ = (0 : Fin 1 → ℝ)
        rw [e₂, zero_smul])
    simpa using congrFun ((y.1.1.2.map_eq_zero_iff).1 e₄) 0

/-- Over a point the second space of the negative of a line is connected off the base point: the
linear injections of a line in the plane form a connected space. -/
theorem joinedIn_trivialLine_two (z z' : (trivialLine Unit).space 2)
    (hz : z ≠ (trivialLine Unit).base 2) (hz' : z' ≠ (trivialLine Unit).base 2) :
    JoinedIn {w | w ≠ (trivialLine Unit).base 2} z z' := by
  let h := finrank_model 1
  let A : ℝ → Matrix (Fin 2 ⊕ Fin 0) (Fin 1) ℝ := fun t =>
    Matrix.of fun i _ => Sum.elim ![Real.cos t, Real.sin t] Fin.elim0 i
  have hA : ∀ t, (A t)ᵀ * A t = 1 := fun t => by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [A, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, ← pow_two,
      Real.cos_sq_add_sin_sq]
  have hsec : ∀ {s : Set ℝ} (γ : ℝ → LineFrames Unit),
      ContinuousOn (fun t => (γ t).2 (Pi.single 0 1) : ℝ → Fin 1 → ℝ) s → ContinuousOn γ s := by
    intro s γ hγ
    refine continuousOn_iff_continuous_domRestrict.2
      ((Bundle.Framing.Sanity.continuous_iff_frameVectors (Fin 1 → ℝ)
        (Bundle.Trivial Unit (Fin 1 → ℝ)) h (s.domRestrict γ)).2 ⟨continuous_const.congr fun _ => Subsingleton.elim () _, fun i => ?_⟩)
    rw [Subsingleton.elim i 0]
    exact (Bundle.Trivial.homeomorphProd Unit (Fin 1 → ℝ)).isInducing.continuous_iff.2
      (((continuous_const (y := ())).prodMk (continuousOn_iff_continuous_domRestrict.1 hγ)).congr
        fun t => Prod.ext (Subsingleton.elim () _) rfl)
  let p₀ : LineFrames Unit := frameAt h () (LinearEquiv.refl ℝ (Fin 1 → ℝ))
  let c : ℝ → Disc (LineFrames Unit) true 2 0 1 := fun t =>
    ⟨(p₀, A t, 0), hA t, fun _ => Matrix.mulVec_zero _, by simp⟩
  have main : ∀ w, w ≠ (trivialLine Unit).base 2 → ∃ θ,
      JoinedIn {w | w ≠ (trivialLine Unit).base 2} w (point h (c θ)) := by
    intro w hw
    obtain ⟨x, rfl⟩ := (eq_base_or_eq_point h w).resolve_left hw
    obtain ⟨y, hyp, hyA, hyv, hj⟩ :=
      joinedIn_zero_vector h x fun e => hw ((point_eq_base_iff h x).2 e)
    obtain ⟨⟨p, B, v⟩, hB, hv, h1⟩ := y
    change v = 0 at hyv
    change Bᵀ * B = 1 at hB
    subst hyv
    obtain ⟨b, f, rfl⟩ := exists_frameAt h p
    let a : ℝ := (f (Pi.single 0 1) : Fin 1 → ℝ) 0
    have ha : a ≠ 0 := fun e => by
      have e' : (f (Pi.single 0 1) : Fin 1 → ℝ) = 0 := by
        rw [eq_smul_single (f (Pi.single 0 1))]
        change a • _ = (0 : Fin 1 → ℝ)
        rw [e, zero_smul]
      simpa using congrFun (f.map_eq_zero_iff.1 e') 0
    let sg : ℝ := a / |a|
    have hsg : sg * sg = 1 := by
      rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_ne_zero ha ha)]
    have hsgB : (sg • B)ᵀ * (sg • B) = 1 := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsg, one_smul, hB]
    let ℓ : ℝ → ℝ := fun t => (1 - t) * |a| + t
    have hℓ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ℓ t ≠ 0 := fun t ht => by
      have : 0 < |a| := abs_pos.2 ha
      have : 0 < ℓ t := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa [ℓ] using this
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) this.le) ht0
      exact this.ne'
    classical
    let γ : ℝ → Disc (LineFrames Unit) true 2 0 1 := fun t =>
      ⟨(frameAt h () (if ht : ℓ t = 0 then LinearEquiv.refl ℝ (Fin 1 → ℝ)
        else scalarFrame (ℓ t) ht), sg • B, 0), hsgB, fun _ => Matrix.mulVec_zero _, by simp⟩
    have hγ : ContinuousOn γ (Set.Icc 0 1) := by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.2
        (ContinuousOn.prodMk (hsec _ ?_) continuousOn_const)
      refine ((continuous_id.smul continuous_const).comp (g := fun r : ℝ =>
        r • (Pi.single 0 1 : Fin 1 → ℝ)) (f := ℓ) (by fun_prop)).continuousOn.congr fun t ht => ?_
      change ((if ht : ℓ t = 0 then LinearEquiv.refl ℝ (Fin 1 → ℝ)
        else scalarFrame (ℓ t) ht : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ)) (Pi.single 0 1)) = _
      rw [dif_neg (hℓ t ht)]
      rfl
    have h01 := joinedIn_point h hγ fun t _ => by simp [γ]
    have e0 : point h ⟨(frameAt h b f, B, 0), hB, hv, h1⟩ = point h (γ 0) := by
      refine (point_eq_point_iff h _ _).2 (Or.inr ⟨?_, rfl⟩)
      refine congrArg (Sigma.mk ()) (LinearMap.ext fun (u : Fin 1 → ℝ) => ?_)
      have hℓ0 : ℓ 0 ≠ 0 := hℓ 0 ⟨le_rfl, zero_le_one⟩
      change B *ᵥ f.symm u = (sg • B) *ᵥ (if ht : ℓ 0 = 0 then LinearEquiv.refl ℝ (Fin 1 → ℝ)
        else scalarFrame (ℓ 0) ht).symm u
      rw [dif_neg hℓ0]
      obtain ⟨r, rfl⟩ : ∃ r, u = f r := ⟨f.symm u, (f.apply_symm_apply u).symm⟩
      have hr : (f r : Fin 1 → ℝ) = (r 0 * a) • Pi.single 0 1 := by
        conv_lhs => rw [eq_smul_single r, map_smul]
        rw [eq_smul_single (f (Pi.single 0 1))]
        change r 0 • a • (Pi.single 0 1 : Fin 1 → ℝ) = _
        rw [smul_smul]
      have hs : (scalarFrame (ℓ 0) hℓ0).symm ((r 0 * a) • Pi.single 0 1) = sg • r := by
        refine (LinearEquiv.symm_apply_eq _).2 ?_
        change _ = ℓ 0 • (sg • r)
        conv_rhs => rw [eq_smul_single r]
        rw [smul_smul, smul_smul]
        congr 1
        simp only [ℓ, sg]
        field_simp
        ring
      rw [f.symm_apply_apply, hr, hs, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, hsg,
        one_smul]
    let z : ℂ := ⟨(sg • B) (Sum.inl 0) 0, (sg • B) (Sum.inl 1) 0⟩
    have hn : ‖z‖ = 1 := by
      have e := congrFun (congrFun hsgB 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.one_apply_eq] at e
      rw [Complex.norm_def, Complex.normSq_mk, e, Real.sqrt_one]
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
    refine ⟨z.arg, ?_⟩
    have hx : point h x = point h x := rfl
    have e1 : point h (γ 1) = point h (c z.arg) := by
      have hℓ1 : ℓ 1 ≠ 0 := hℓ 1 ⟨zero_le_one, le_rfl⟩
      refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · change frameAt h () (if ht : ℓ 1 = 0 then LinearEquiv.refl ℝ (Fin 1 → ℝ)
          else scalarFrame (ℓ 1) ht) = p₀
        rw [dif_neg hℓ1]
        refine congrArg (frameAt h ()) (LinearEquiv.ext fun u => ?_)
        change ℓ 1 • u = u
        simp [ℓ]
      · ext i j
        rw [Subsingleton.elim j 0]
        rcases i with i | i
        · fin_cases i
          · change (sg • B) (Sum.inl 0) 0 = Real.cos z.arg
            rw [Complex.cos_arg hz0, hn, div_one]
          · change (sg • B) (Sum.inl 1) 0 = Real.sin z.arg
            rw [Complex.sin_arg, hn, div_one]
        · exact i.elim0
    exact hj.trans ((e0 ▸ h01).trans (e1 ▸ JoinedIn.refl (e1 ▸ h01.target_mem)))
  obtain ⟨θ, hθ⟩ := main z hz
  obtain ⟨θ', hθ'⟩ := main z' hz'
  refine hθ.trans (JoinedIn.trans ?_ hθ'.symm)
  let γ : ℝ → Disc (LineFrames Unit) true 2 0 1 := fun t => c ((1 - t) * θ + t * θ')
  have hc : Continuous c := by
    refine Continuous.subtype_mk (continuous_const.prodMk (Continuous.prodMk ?_ continuous_const)) _
    refine continuous_pi fun i => continuous_pi fun _ => ?_
    rcases i with i | i
    · fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
    · exact i.elim0
  have h01 := joinedIn_point h (hc.comp (by fun_prop : Continuous fun t : ℝ =>
    (1 - t) * θ + t * θ')).continuousOn fun t _ => by
      change (0 : Fin 2 ⊕ Fin 0 → ℝ) ⬝ᵥ 0 ≠ 1
      simp
  simpa [γ] using h01

end Lines

section Mobius

/-- The fibres of the Möbius bundle. -/
abbrev MobiusLine (z : Circle) : Type := Bundle.moebiusCore.Fiber z

/-- The rank of the model fibre of the Möbius bundle. -/
theorem finrank_mobius : Module.finrank ℝ ℝ = 1 :=
  Module.finrank_self ℝ

/-- The bases of the fibres of the Möbius bundle. -/
abbrev MobiusFrames : Type :=
  (Bundle.frameBundle ℝ MobiusLine finrank_mobius).E

/-- The basis of a fibre of the Möbius bundle given by a vector other than zero. -/
noncomputable def vectorFrame (v : TotalSpace ℝ MobiusLine)
    (hv : (v.2 : ℝ) ≠ 0) : MobiusFrames :=
  frameAt finrank_mobius v.1 ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).trans
    (LinearEquiv.smulOfUnit (Units.mk0 (v.2 : ℝ) hv)))

/-- The bases of the fibres of the Möbius bundle form a path-connected space: they are the
vectors other than zero, which wind once round while the circle is run round twice. -/
theorem pathConnectedSpace_mobiusFrames : PathConnectedSpace MobiusFrames := by
  have hne : ∀ p : ℝ × ℝ, (show ℝ from (Bundle.moebiusLift p).2) ≠ 0 := fun p =>
    mul_ne_zero (Real.exp_ne_zero _) (Bundle.moebiusDirection_ne_zero _)
  let Φ : ℝ × ℝ → MobiusFrames := fun p => vectorFrame (Bundle.moebiusLift p) (hne p)
  have hΦ : Continuous Φ := by
    refine (Bundle.Framing.Sanity.continuous_iff_frameVectors ℝ MobiusLine finrank_mobius Φ).2
      ⟨(FiberBundle.continuous_proj ℝ MobiusLine).comp Bundle.continuous_moebiusLift, fun i => ?_⟩
    refine Bundle.continuous_moebiusLift.congr fun p => ?_
    rw [Subsingleton.elim i 0]
    refine congrArg (TotalSpace.mk (Bundle.moebiusLift p).1) ?_
    change (show ℝ from (Bundle.moebiusLift p).2) =
      (show ℝ from (Bundle.moebiusLift p).2) * (Pi.single 0 1 : Fin 1 → ℝ) 0
    rw [Pi.single_eq_same]
    exact (mul_one (show ℝ from (Bundle.moebiusLift p).2)).symm
  have hsurj : Function.Surjective Φ := fun q => by
    obtain ⟨z, f, rfl⟩ := exists_frameAt finrank_mobius q
    have hv : (f (Pi.single 0 1) : ℝ) ≠ 0 := fun e => by
      simpa using congrFun (f.map_eq_zero_iff.1 e) 0
    obtain ⟨p, hp⟩ : (⟨z, f (Pi.single 0 1)⟩ : TotalSpace ℝ MobiusLine) ∈
        Set.range Bundle.moebiusLift := by
      rw [Bundle.range_moebiusLift]
      exact hv
    refine ⟨p, ?_⟩
    have key : ∀ (v : TotalSpace ℝ MobiusLine) (hw : (v.2 : ℝ) ≠ 0),
        v = ⟨z, f (Pi.single 0 1)⟩ → vectorFrame v hw = frameAt finrank_mobius z f := by
      rintro v hw rfl
      refine congrArg (frameAt finrank_mobius z) (LinearEquiv.ext fun u => ?_)
      have hu : f u = u 0 • f (Pi.single 0 1) := by
        rw [← map_smul]
        exact congrArg f (eq_smul_single u)
      rw [hu]
      change (show ℝ from f (Pi.single 0 1)) * u 0 = u 0 * (show ℝ from f (Pi.single 0 1))
      exact mul_comm _ _
    exact key _ _ hp
  exact hsurj.pathConnectedSpace hΦ

/-- The spectrum of the negative of the Möbius bundle. -/
noncomputable abbrev mobiusSpectrum : SequentialSpectrum.{0} :=
  Bundle.negThomSpectrum ℝ MobiusLine finrank_mobius

/-- The first space of the negative of the Möbius bundle is connected off the base point: the
non-zero linear functions on the fibres form the connected double cover of the circle. -/
theorem joinedIn_mobius (z z' : mobiusSpectrum.space 1) (hz : z ≠ mobiusSpectrum.base 1)
    (hz' : z' ≠ mobiusSpectrum.base 1) :
    JoinedIn {w | w ≠ mobiusSpectrum.base 1} z z' := by
  let h := finrank_mobius
  let one : Matrix (Fin 1 ⊕ Fin 0) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  have hone : oneᵀ * one = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [one, Matrix.mul_apply]
  let Φ : MobiusFrames → mobiusSpectrum.space 1 := fun p =>
    point h ⟨(p, one, 0), hone, fun _ => Matrix.mulVec_zero _, by simp⟩
  have hΦ : Continuous Φ := (continuous_space_mk _).comp
    (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _)
  have := pathConnectedSpace_mobiusFrames
  let p₀ : MobiusFrames := PathConnectedSpace.nonempty.some
  have main : ∀ w, w ≠ mobiusSpectrum.base 1 →
      JoinedIn {w | w ≠ mobiusSpectrum.base 1} (Φ p₀) w := by
    intro w hw
    obtain ⟨x, rfl⟩ := (eq_base_or_eq_point h w).resolve_left hw
    have hc : Fintype.card (Fin 1 ⊕ Fin 0) = 1 := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hv : x.1.2.2 = 0 := eq_zero_of_frame_of_card_eq x.2.1 hc (x.2.2.1 rfl)
    obtain ⟨g, hg⟩ := exists_orthogonal_of_range_eq (show x.1.2.1ᵀ * x.1.2.1 = 1 from x.2.1) hone
      ((range_eq_top_of_card_eq x.2.1 hc).trans (range_eq_top_of_card_eq hone hc).symm)
    have e : point h x = Φ (g • x.1.1) := by
      refine (Space.mk_smul g x).symm.trans (congrArg (Space.mk _) (Subtype.ext ?_))
      exact (disc_smul_val _ g x).trans (Prod.ext rfl (Prod.ext hg.symm hv))
    obtain ⟨γ⟩ := PathConnectedSpace.joined p₀ (g • x.1.1)
    exact e ▸ ⟨γ.map hΦ, fun t e' => by
      simpa using (point_eq_base_iff h _).1 e'⟩
  exact (main z hz).symm.trans (main z' hz')

/-- A non-example: the negative of the Möbius bundle is not that of the trivial line over the
circle, whose first space is disconnected off the base point. -/
theorem isEmpty_iso_mobius_trivialLine : IsEmpty (mobiusSpectrum ≅ trivialLine Circle) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨z, z', hz, hz', hno⟩ := exists_not_joinedIn_trivialLine (X := Circle)
  have hb := e.hom.app_base 1
  have hl : ∀ w, e.hom.app 1 (e.inv.app 1 w) = w := fun w =>
    congrArg (fun F : trivialLine Circle ⟶ trivialLine Circle => F.app 1 w) e.inv_hom_id
  have hr : ∀ w, e.inv.app 1 (e.hom.app 1 w) = w := fun w =>
    congrArg (fun F : mobiusSpectrum ⟶ mobiusSpectrum => F.app 1 w) e.hom_inv_id
  have pre : ∀ w, w ≠ (trivialLine Circle).base 1 → e.inv.app 1 w ≠ mobiusSpectrum.base 1 :=
    fun w hw e' => hw (by rw [← hl w, e', hb])
  obtain ⟨γ, hγ⟩ := joinedIn_mobius _ _ (pre z hz) (pre z' hz')
  refine hno ⟨(γ.map (e.hom.app 1).continuous).cast (hl z).symm (hl z').symm, fun t e' => hγ t ?_⟩
  change (e.hom.app 1) (γ t) = _ at e'
  rw [← hr (γ t), e', e.inv.app_base]

end Mobius

section Values

/-- The negative of a line over a point starts in level one. -/
theorem subsingleton_line_point_zero :
    Subsingleton ((Bundle.negThomSpectrum (Fin 1 → ℝ) (Bundle.Trivial Unit (Fin 1 → ℝ))
      (Module.finrank_fin_fun ℝ)).space 0) :=
  subsingleton_space (finrank_model 1) zero_lt_one

/-- In level one the negative of a line over a point has an isolated base point: the complement
of a line in `ℝ¹` is zero. -/
theorem isOpen_singleton_base_line_point :
    IsOpen ({(Bundle.negThomSpectrum (Fin 1 → ℝ) (Bundle.Trivial Unit (Fin 1 → ℝ))
      (Module.finrank_fin_fun ℝ)).base 1} : Set ((Bundle.negThomSpectrum (Fin 1 → ℝ)
        (Bundle.Trivial Unit (Fin 1 → ℝ)) (Module.finrank_fin_fun ℝ)).space 1)) :=
  isOpen_singleton_base_rank (finrank_model 1)

/-- The negative of the bundle of rank zero over two points sees both of them. -/
theorem exists_ne_rankZero_bool :
    ∃ z z' : (Bundle.negThomSpectrum (Fin 0 → ℝ) (Bundle.Trivial Bool (Fin 0 → ℝ))
      (Module.finrank_fin_fun ℝ)).space 0,
      z ≠ (Bundle.negThomSpectrum (Fin 0 → ℝ) (Bundle.Trivial Bool (Fin 0 → ℝ))
        (Module.finrank_fin_fun ℝ)).base 0 ∧
      z' ≠ (Bundle.negThomSpectrum (Fin 0 → ℝ) (Bundle.Trivial Bool (Fin 0 → ℝ))
        (Module.finrank_fin_fun ℝ)).base 0 ∧ z ≠ z' := by
  obtain ⟨Φ, hb⟩ := exists_homeomorph_space_zero (X := Bool)
    (E := Bundle.Trivial Bool (Fin 0 → ℝ)) (finrank_model 0)
  refine ⟨Φ.symm (Sum.inl true), Φ.symm (Sum.inl false), ?_, ?_, fun e => ?_⟩
  · intro e
    exact Sum.inl_ne_inr ((Φ.symm_apply_eq).1 e |>.trans hb)
  · intro e
    exact Sum.inl_ne_inr ((Φ.symm_apply_eq).1 e |>.trans hb)
  · simpa using Φ.symm.injective e

/-- In level two the negative of a line over a point is connected off the base point. -/
theorem joinedIn_line_point_two :
    ∀ z z' : (Bundle.negThomSpectrum (Fin 1 → ℝ) (Bundle.Trivial Unit (Fin 1 → ℝ))
      (Module.finrank_fin_fun ℝ)).space 2,
      z ≠ (Bundle.negThomSpectrum (Fin 1 → ℝ) (Bundle.Trivial Unit (Fin 1 → ℝ))
        (Module.finrank_fin_fun ℝ)).base 2 →
      z' ≠ (Bundle.negThomSpectrum (Fin 1 → ℝ) (Bundle.Trivial Unit (Fin 1 → ℝ))
        (Module.finrank_fin_fun ℝ)).base 2 →
      JoinedIn {w | w ≠ (Bundle.negThomSpectrum (Fin 1 → ℝ) (Bundle.Trivial Unit (Fin 1 → ℝ))
        (Module.finrank_fin_fun ℝ)).base 2} z z' :=
  joinedIn_trivialLine_two

/-- In level one the negative of the Möbius bundle is connected off the base point. -/
theorem joinedIn_mobius_one :
    ∀ z z' : (Bundle.negThomSpectrum ℝ Bundle.moebiusCore.Fiber
      (Module.finrank_self ℝ)).space 1,
      z ≠ (Bundle.negThomSpectrum ℝ Bundle.moebiusCore.Fiber
        (Module.finrank_self ℝ)).base 1 →
      z' ≠ (Bundle.negThomSpectrum ℝ Bundle.moebiusCore.Fiber
        (Module.finrank_self ℝ)).base 1 →
      JoinedIn {w | w ≠ (Bundle.negThomSpectrum ℝ Bundle.moebiusCore.Fiber
        (Module.finrank_self ℝ)).base 1} z z' :=
  joinedIn_mobius

end Values

end Bundle.negThomSpectrum.Sanity
