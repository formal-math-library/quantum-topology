import Canon.CobordismProgram.CobordismCategory.FrameReplacement
import Canon.CobordismProgram.TangentialStructure.Sanity
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameLifts
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameReplacement
import Canon.Topology.Homotopy.SerreFibration.Sanity
import Canon.Topology.InfiniteGrassmannian.Sanity

/-!
# Tests of the frame replacement of a map to `BO(d)`

The points of the frame replacement are the isomorphisms from the planes of a map to `BO(d)` to
planes of `ℝ^∞`. The frame replacement of every map is a Serre fibration that is homotopy equivalent
to the map over `BO(d)`, and its strict lifts are the bundle maps.
-/

noncomputable section

namespace ComparisonTheorems.CobordismCategory.FrameReplacementSanity

open Bundle CobordismProgram CobordismProgram.Theta TangentialFibre

variable {d : ℕ} {B : Type} [TopologicalSpace B] (θ : C(B, TopCat.infiniteGrassmannian d))

/-- **The frame replacement is a Serre fibration**, whatever the map is. -/
theorem isSerreFibration_frameReplacement : (frameReplacement θ).IsSerreFibration :=
  Topological.isSerreFibration_frames θ

/-- **It replaces the map**: there is a homotopy equivalence over `BO(d)`. -/
theorem exists_homotopyEquiv : ∃ e : ContinuousMap.HomotopyEquiv B (FrameReplacement θ),
    (frameReplacement θ).comp e.toFun = θ :=
  ⟨Topological.framesHomotopyEquiv θ, rfl⟩

/-- **Its points are the isomorphisms from the planes of `θ` to planes of `ℝ^∞`.** A family of them
is continuous exactly when its points of `B`, its planes and the images of all continuous families
of vectors are. -/
theorem exists_equiv_isomorphisms : ∃ e : FrameReplacement θ ≃
      (b : B) × (V : TopCat.infiniteGrassmannian d) × ((θ b).1 ≃ₗ[ℝ] V.1),
    (∀ y, frameReplacement θ y = (e y).2.1) ∧
    ∀ {T : Type} [TopologicalSpace T] (f : T → FrameReplacement θ), Continuous f ↔
      Continuous (fun t => (e (f t)).1) ∧ Continuous (fun t => (e (f t)).2.1) ∧
      ∀ v : ∀ t, (θ (e (f t)).1).1, (∀ n, Continuous fun t => (v t : ℕ →₀ ℝ) n) →
        ∀ n, Continuous fun t => ((e (f t)).2.2 (v t) : ℕ →₀ ℝ) n := by
  let e : FrameReplacement θ ≃
      (b : B) × (V : TopCat.infiniteGrassmannian d) × ((θ b).1 ≃ₗ[ℝ] V.1) :=
    { toFun := fun y => ⟨y.1.1, y.1.2.1, Topological.frameEquiv θ y⟩
      invFun := fun p => Topological.frameOf θ p.1 (θ p.1) p.2.1 rfl p.2.2
      left_inv := fun y => Subtype.ext (Prod.ext rfl (Prod.ext rfl
        (funext fun m => Topological.frameEquiv_projColumn θ y m)))
      right_inv := fun p => congrArg (fun L => (⟨p.1, p.2.1, L⟩ : (b : B) ×
        (V : TopCat.infiniteGrassmannian d) × ((θ b).1 ≃ₗ[ℝ] V.1)))
          (Topological.frameEquiv_frameOf θ p.1 p.2.1 p.2.2) }
  refine ⟨e, fun _ => rfl, fun f => ⟨fun hf => ?_, fun ⟨hb, hV, hv⟩ => ?_⟩⟩
  · have hf' : Continuous fun t => (f t).1 := continuous_subtype_val.comp hf
    refine ⟨hf'.fst, hf'.snd.fst, fun v hv n => ?_⟩
    refine FurtherTheorems.TangentialFibration.continuous_map_of_span
      (F := fun t => θ (f t).1.1) (u := fun m t => projColumn (θ (f t).1.1) m)
      (fun m n => (continuous_projColumn m n).comp (θ.continuous.comp hf'.fst))
      (fun t => span_projColumn _) (fun m t => (projColumn_spec _ m).1)
      (fun t => Finsupp.lapply n ∘ₗ (f t).1.2.1.1.subtype ∘ₗ
        (Topological.frameEquiv θ (f t)).toLinearMap) (fun m => ?_) hv fun t => (v t).2
    exact ((continuous_apply n).comp ((continuous_apply m).comp hf'.snd.snd)).congr fun t =>
      (congrFun (Topological.frameEquiv_projColumn θ (f t) m) n).symm
  · refine continuous_induced_rng.2 (hb.prodMk (hV.prodMk (continuous_pi fun m =>
      continuous_pi fun n => ?_)))
    exact (hv (fun t => ⟨projColumn (θ (f t).1.1) m, (projColumn_spec _ m).1⟩)
      (fun n => (continuous_projColumn m n).comp (θ.continuous.comp hb)) n).congr fun t =>
        congrFun (Topological.frameEquiv_projColumn θ (f t) m) n

/-- A map of the total spaces of the bundles of two maps to `BO(d)` is a bundle map: it is
continuous and takes each fibre to one by a linear isomorphism. -/
def IsBundleMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {η : C(X, TopCat.infiniteGrassmannian d)} {ζ : C(Y, TopCat.infiniteGrassmannian d)}
    (φ : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre η) →
      TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre ζ)) : Prop :=
  Continuous φ ∧ ∀ x, ∃ (y : Y) (L : TangentialFibre η x ≃ₗ[ℝ] TangentialFibre ζ y),
    ∀ v, φ ⟨x, v⟩ = ⟨y, L v⟩

/-- The lift of a bundle map to `θ^*γ_d` through the space of frames. -/
theorem existsUnique_lift {Y : Type} [TopologicalSpace Y] (f : C(Y, TopCat.infiniteGrassmannian d))
    (φ : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre f) →
      TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) (hφ : IsBundleMap φ) :
    ∃! g : C(Y, Topological.FrameSpace θ), (Topological.frames θ).comp g = f ∧
      ∀ s t, t.proj = g s.proj → vec t.snd = vec s.snd → φ s = StrictLifts.fromFrames θ t := by
  obtain ⟨hφ, hL⟩ := hφ
  choose b L hL using hL
  have hz : ∀ (w : ∀ y, TangentialFibre f y), (∀ m, Continuous fun y => vec (w y) m) →
      Continuous fun y => φ ⟨y, w y⟩ := fun w hw =>
    hφ.comp ((TangentialStructureSanity.continuous_iff_proj_coords f _).2 ⟨continuous_id, hw⟩)
  have hb : Continuous b :=
    ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)).comp
      (hz (fun y => 0) fun m => continuous_const)).congr fun y => congrArg TotalSpace.proj (hL y 0)
  let c (y : Y) (m : ℕ) : TangentialFibre f y := (⟨projColumn (f y) m, (projColumn_spec _ m).1⟩ :
    ↥(f y).1)
  have hc : ∀ m n, Continuous fun y => vec (c y m) n := fun m n =>
    (continuous_projColumn m n).comp f.continuous
  let g : C(Y, Topological.FrameSpace θ) := ⟨fun y => Topological.frameOf θ (b y) (θ (b y)) (f y)
    rfl (L y).symm, Topological.continuous_frameOf hb (fun _ => rfl) f.continuous
      (fun y => (L y).symm) fun m n => (((TangentialStructureSanity.continuous_iff_proj_coords
        θ _).1 (hz (fun y => c y m) (hc m))).2 n).congr fun y =>
          congrArg (fun t => vec t.snd n) (hL y _)⟩
  have hg : ∀ y (v : TangentialFibre f y) (w : TangentialFibre (Topological.frames θ) (g y)),
      vec w = vec v → φ ⟨y, v⟩ = StrictLifts.fromFrames θ ⟨g y, w⟩ := fun y v w h => by
    obtain rfl : w = v := Subtype.ext h
    exact (hL y w).trans (congrArg (fun e : (θ (b y)).1 ≃ₗ[ℝ] (f y).1 => (⟨b y, e.symm w⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)))
      (Topological.frameEquiv_frameOf θ (b y) (f y) (L y).symm)).symm
  refine ⟨g, ⟨rfl, ?_⟩, fun g' ⟨h₁, h₂⟩ => ContinuousMap.ext fun y => ?_⟩
  · rintro ⟨y, v⟩ ⟨_, w⟩ rfl h
    exact hg y v w h
  · have key : ∀ (v : TangentialFibre f y) (w : TangentialFibre (Topological.frames θ) (g' y))
        (w' : TangentialFibre (Topological.frames θ) (g y)), vec w = vec v → vec w' = vec v →
        StrictLifts.fromFrames θ ⟨g' y, w⟩ = StrictLifts.fromFrames θ ⟨g y, w'⟩ :=
      fun v w w' h h' => (h₂ ⟨y, v⟩ ⟨g' y, w⟩ rfl h).symm.trans (hg y v w' h')
    have hy : Topological.frames θ (g' y) = f y := DFunLike.congr_fun h₁ y
    refine Topological.frame_eq_of_inverseColumn (congrArg TotalSpace.proj (key 0 0 0 rfl rfl)) hy
      (funext fun m => congrArg
        (fun t : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) => ⇑(vec t.snd))
          (key (c y m)
        (⟨projColumn (Topological.frames θ (g' y)) m, (projColumn_spec _ m).1⟩ :
          ↥(Topological.frames θ (g' y)).1) (c y m) (congrArg (projColumn · m) hy) rfl))

/-- **Strict lifts through the frame replacement are the bundle maps**: its bundle has a bundle map
to `θ^*γ_d`, and each bundle map from `f^*γ_d` to `θ^*γ_d` comes from it by exactly one lift
of `f`. -/
theorem exists_universal_bundleMap :
    ∃ ε : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frameReplacement θ)) →
      TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ), IsBundleMap ε ∧
    ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y, TopCat.infiniteGrassmannian d))
      (φ : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre f) →
        TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)), IsBundleMap φ →
      ∃! g : C(Y, FrameReplacement θ), (frameReplacement θ).comp g = f ∧
        ∀ s t, t.proj = g s.proj → vec t.snd = vec s.snd → φ s = ε t :=
  ⟨StrictLifts.fromFrames θ, ⟨StrictLifts.continuous_fromFrames θ, StrictLifts.exists_fromFrames θ⟩,
    existsUnique_lift θ⟩

/-- A line is spanned by each of its non-zero vectors. -/
theorem eq_span_singleton {V : TopCat.infiniteGrassmannian 1} {v : ℕ →₀ ℝ} (hv : v ∈ V.1)
    (h : v ≠ 0) : V.1 = Submodule.span ℝ {v} := by
  have := finiteDimensional V
  refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hv) ?_).symm
  rw [finrank_span_singleton h, Theta.finrank_eq V]

/-- Lines are isomorphic, by an isomorphism that takes a given vector to a given one. -/
theorem exists_equiv_span {W : Submodule ℝ (ℕ →₀ ℝ)} {u v : ℕ →₀ ℝ}
    (hW : W = Submodule.span ℝ {u}) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ L : W ≃ₗ[ℝ] Submodule.span ℝ {v}, ∀ h : u ∈ W, (L ⟨u, h⟩ : ℕ →₀ ℝ) = v := by
  subst hW
  refine ⟨(LinearEquiv.toSpanNonzeroSingleton ℝ _ u hu).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton ℝ _ v hv), fun h => ?_⟩
  rw [LinearEquiv.trans_apply, show (LinearEquiv.toSpanNonzeroSingleton ℝ _ u hu).symm ⟨u, h⟩ = 1
    from (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (by simp))]
  simp

/-- Some unit vector has a non-zero projection to a line. -/
theorem exists_projColumn_ne_zero (W : TopCat.infiniteGrassmannian 1) :
    ∃ m, projColumn W m ≠ 0 := by
  by_contra! h
  have hW : W.1 = ⊥ := by
    rw [← span_projColumn, Submodule.span_eq_bot]
    rintro _ ⟨m, rfl⟩
    exact h m
  exact TopCat.infiniteGrassmannian.Sanity.ne_bot 1 one_ne_zero W hW

/-- **The frame replacement of a single line** is the space of the non-zero vectors of `ℝ^∞`, each
of them lying over the line that it spans. -/
theorem exists_equiv_ne_zero (θ : C(Unit, TopCat.infiniteGrassmannian 1)) :
    ∃ e : FrameReplacement θ ≃ {v : ℕ →₀ ℝ // v ≠ 0}, (∀ n, Continuous fun y => (e y).1 n) ∧
      ∀ y, (frameReplacement θ y).1 = Submodule.span ℝ {(e y).1} := by
  obtain ⟨k, hk⟩ := exists_projColumn_ne_zero (θ ())
  let u : (θ ()).1 := ⟨projColumn (θ ()) k, (projColumn_spec _ k).1⟩
  have hu : u ≠ 0 := fun h => hk (congrArg Subtype.val h)
  let f (y : Topological.FrameSpace θ) : {v : ℕ →₀ ℝ // v ≠ 0} :=
    ⟨Topological.frameEquiv θ y u, fun h => hu (by simpa using h)⟩
  have hspan (y) : (Topological.frames θ y).1 = Submodule.span ℝ {(f y).1} :=
    eq_span_singleton (Topological.frameEquiv θ y u).2 (f y).2
  have hinj : Function.Injective f := fun y y' h => by
    have h' : (f y).1 = (f y').1 := congrArg Subtype.val h
    have hy : Topological.frames θ y = Topological.frames θ y' :=
      Subtype.ext (by rw [hspan, hspan, h'])
    refine Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext hy (funext fun m => ?_)))
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c • u = ⟨projColumn (θ ()) m, (projColumn_spec _ m).1⟩ := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (eq_span_singleton u.2 hk ▸ (projColumn_spec (θ ()) m).1)
      exact ⟨c, Subtype.ext hc⟩
    have key (y : Topological.FrameSpace θ) : y.1.2.2 m = ⇑(c • (f y).1) := by
      refine (Topological.frameEquiv_projColumn θ y m).symm.trans ?_
      refine congrArg DFunLike.coe ((congrArg (fun w => (Topological.frameEquiv θ y w : ℕ →₀ ℝ))
        hc.symm).trans ?_)
      exact congrArg Subtype.val (map_smul _ c u)
    rw [key, key, h']
  refine ⟨Equiv.ofBijective f ⟨hinj, fun v => ?_⟩, fun n => ?_, hspan⟩
  · let V : TopCat.infiniteGrassmannian 1 := ⟨Submodule.span ℝ {v.1}, by
      rw [← Module.finrank_eq_rank, finrank_span_singleton v.2, Nat.cast_one]⟩
    obtain ⟨L, hL⟩ := exists_equiv_span (eq_span_singleton u.2 hk) hk v.2
    refine ⟨Topological.frameOf θ () (θ ()) V rfl L, Subtype.ext ?_⟩
    exact (congrArg (fun e : (θ ()).1 ≃ₗ[ℝ] V.1 => (e u : ℕ →₀ ℝ))
      (Topological.frameEquiv_frameOf θ () V L)).trans (hL _)
  · exact ((continuous_apply n).comp ((continuous_apply k).comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtype_val)))).congr fun y =>
        congrFun (Topological.frameEquiv_projColumn θ y k).symm n

open TopCat.infiniteGrassmannian.Sanity (line continuous_line line_zero_ne_line_pi_div_two)

/-- **A single line is no Serre fibration** over `BO(1)`: lines can move away from it. So it has to
be replaced. -/
theorem not_isSerreFibration_line :
    ¬ (ContinuousMap.const Unit (line 0)).IsSerreFibration := fun h => by
  obtain ⟨δ, -, hδ⟩ := ContinuousMap.SerreFibrationSanity.exists_path_lift h ()
    ⟨fun t => line (t * (Real.pi / 2)), by
      exact continuous_line.comp (continuous_subtype_val.mul continuous_const)⟩
    (congrArg line (zero_mul _))
  exact line_zero_ne_line_pi_div_two ((DFunLike.congr_fun hδ 1).trans (congrArg line (one_mul _)))

/-- Over the empty space there is nothing. -/
theorem isEmpty_frameReplacement (θ : C(Empty, TopCat.infiniteGrassmannian d)) :
    IsEmpty (FrameReplacement θ) :=
  ⟨fun y => y.1.1.elim⟩

end ComparisonTheorems.CobordismCategory.FrameReplacementSanity

end
