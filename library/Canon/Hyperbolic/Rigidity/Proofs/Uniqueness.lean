/-
Mostow–Prasad rigidity: the proof of uniqueness.
-/
import Canon.Hyperbolic.Rigidity.Statements
import Canon.Lemmas.Hyperbolic.Rigidity.DevelopingCoverLift
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Volume
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Lemmas.Hyperbolic.Rigidity.LiftEquivariance
import Canon.Lemmas.Hyperbolic.Rigidity.QuotientVolume

/-!
# Uniqueness in Mostow–Prasad rigidity: proof

The proof of `Hyperbolic.isometry_eq_of_isRealizedBy`: two isometries of complete hyperbolic
manifolds of finite volume that induce the same isomorphism of fundamental groups are equal,
because their lifts to hyperbolic space differ by an isometry that commutes with a group of deck
transformations of finite covolume, and such a group has trivial centraliser.
-/

open scoped Manifold ContDiff ContinuousMap
open Bundle Riemannian

universe u v

namespace Hyperbolic

open HyperboloidCoord (IsModel)

variable {n : ℕ} {M : Type u} {N : Type v}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

omit [SecondCountableTopology M] [ConnectedSpace M] in
/-- An isometry of the model that commutes with the deck transformations of a developing cover of
a hyperbolic manifold of finite volume is the identity. -/
theorem IsDevelopingCover.apply_eq_of_commute {X : Type*} [MetricSpace X]
    {c : X → EuclideanSpace ℝ (Fin n)} {hm : IsModel c}
    (hdim : ∀ ξ : EuclideanSpace ℝ (Fin n), ∃ η : EuclideanSpace ℝ (Fin n),
      ‖η‖ = 1 ∧ inner ℝ η ξ = 0)
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {Φ : EuclideanSpace ℝ (Fin n) → M}
    (hΦ : IsDevelopingCover hm g Φ) (hgv : Riemannian.volume g < ⊤)
    (htr : ∀ x y : X, ∃ γ : X ≃ᵢ X, γ x = y) (T : X ≃ᵢ X)
    (hT : ∀ S : X ≃ᵢ X, (∀ x, Φ (c (S x)) = Φ (c x)) → ∀ x, T (S x) = S (T x)) (x : X) :
    T x = x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨η, hη, -⟩ := hdim 0
    exact nontrivial_of_ne η 0 fun h => by simp [h] at hη
  have : ProperSpace X := hm.properSpace
  obtain ⟨_, _⟩ := IsDevelopingCover.simplyConnectedSpace hm
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  set p : X → M := fun x => Φ (c x) with hp
  have hcov : IsCoveringMap p := hΦ.isCoveringMap_comp
  set Γ := HyperboloidCoord.KillingHopf.deckGroup p with hΓ
  have hΓmem : ∀ {S : X ≃ᵢ X}, S ∈ Γ ↔ ∀ z, p (S z) = p z := fun {S} => Iff.rfl
  have hfree : ∀ S ∈ Γ, ∀ z, S z = z → S = 1 := fun S hS z hz =>
    hcov.deck_ext (hΓmem.1 hS) (fun _ => rfl) hz
  have hprop : ∀ (o : X) (r : ℝ), {S : X ≃ᵢ X | S ∈ Γ ∧ dist o (S o) ≤ r}.Finite := fun o r => by
    refine Set.Finite.of_finite_image (f := fun S : X ≃ᵢ X => S o)
      ((hcov.finite_fiber_inter_closedBall (p o) o r).subset ?_) ?_
    · rintro _ ⟨S, ⟨hS, hd⟩, rfl⟩
      exact ⟨hΓmem.1 hS o, by rwa [Metric.mem_closedBall, dist_comm]⟩
    · intro S hS S' hS' h
      exact hcov.deck_ext (hΓmem.1 hS.1) (hΓmem.1 hS'.1) h
  have : Countable Γ := by
    obtain ⟨o, -⟩ := hm.surjective 0
    refine ((Set.countable_iUnion fun k : ℕ => (hprop o k).countable).mono
      (s₁ := (Γ : Set (X ≃ᵢ X))) fun S hS => ?_).to_subtype
    obtain ⟨k, hk⟩ := exists_nat_ge (dist o (S o))
    exact Set.mem_iUnion.2 ⟨k, hS, hk⟩
  have hsep : ∀ z : X, ∃ W : Set X, IsOpen W ∧ z ∈ W ∧
      ∀ S ∈ Γ, S ≠ 1 → Disjoint (S '' W) W := fun z => by
    obtain ⟨s, -, hs⟩ := hΦ.exists_localInverse (c z)
    obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1 hs
    refine ⟨c ⁻¹' W, hWo.preimage hm.continuous, hzW, fun S hS hS1 => Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩ hb
    refine hS1 (hfree S hS a (hm.injective ?_))
    rw [← hW _ hb, ← hW _ ha]
    exact congrArg s (hΓmem.1 hS a)
  have : NeZero n := ⟨by
    rintro rfl
    exact false_of_nontrivial_of_subsingleton (EuclideanSpace ℝ (Fin 0))⟩
  set ν : MeasureTheory.Measure X :=
    (HyperboloidCoord.volumeMeasure n).map hm.toHomeomorph.symm with hν
  have himg : ∀ A : Set X, MeasurableSet A → MeasurableSet (c '' A) ∧
      ν A = HyperboloidCoord.volumeMeasure n (c '' A) := fun A hA => by
    refine ⟨hm.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hA, ?_⟩
    rw [hν, MeasureTheory.Measure.map_apply hm.toHomeomorph.symm.continuous.measurable hA,
      ← hm.toHomeomorph.image_eq_preimage_symm]
    rfl
  have hinv : ∀ S ∈ Γ, ∀ A : Set X, MeasurableSet A → ν (S '' A) = ν A := fun S _ A hA => by
    have hSA : MeasurableSet (S '' A) :=
      S.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hA
    rw [(himg _ hSA).2, (himg A hA).2]
    exact (hm.volumeMeasure_image_isometryEquiv S (himg A hA).1).2
  obtain ⟨o, -⟩ := hm.surjective 0
  have hball : ∀ z, HyperboloidCoord.volumeMeasure n (c '' Metric.ball o 1) ≤
      ν (Metric.ball z 1) := fun z => by
    rw [(himg _ measurableSet_ball).2, hm.volumeMeasure_ball_eq htr o z]
  refine dist_eq_zero.1 (HyperboloidCoord.apply_eq_of_commute_of_finite_covolume hm.cosh_dist hdim
    hm.surjective Γ ν hinv hsep hprop (hm.volumeMeasure_ball_pos o one_pos).ne' hball hgv.ne
    (fun B hB hd => ?_) T T.isometry (fun S hS => hT S (hΓmem.1 hS)) x)
  rw [(himg B hB).2]
  refine hΦ.volumeMeasure_image_le_volume Γ (fun a b hab => ?_) (himg B hB).1 hd
  obtain ⟨S, hS, hS'⟩ := hΦ.exists_deck a b hab
  exact ⟨S, hS', hS⟩

set_option linter.unusedSectionVars false in -- the binders are those of the statement
/-- **Mostow–Prasad rigidity, uniqueness.**

Route: The standard argument. The manifolds are covered by hyperbolic space by local isometries
(Killing–Hopf, `Hyperbolic.exists_isDevelopingCover`), the two isometries lift to isometries of
hyperbolic space (`Hyperbolic.IsDevelopingCover.exists_isometryEquiv_eq_of_lift`) that, inducing the
same homomorphism, conjugate each deck transformation to the same one
(`IsCoveringMap.exists_lifts_comp_eq_of_conj`), so the quotient of the lifts centralises the deck
group. Finite volume makes the limit set of the deck group the whole sphere at infinity
(`Hyperbolic.HyperboloidCoord.exists_klein_near_of_finite_covolume`), so this centraliser is trivial
and the isometries are equal. The covering is built without the exponential map, from the flat
connection whose parallel sections are hyperboloid coordinates (`Hyperbolic.exists_develop`). Only
dimension at least two is used. -/
theorem isometry_eq_of_isRealizedBy_proved (hn : 3 ≤ n)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x))
    (hgc : IsComplete g) (hg : HasConstantCurvature g (-1)) (hgv : Riemannian.volume g < ⊤)
    (hhc : IsComplete h) (hh : HasConstantCurvature h (-1)) (_hhv : Riemannian.volume h < ⊤)
    (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y)
    (f f' : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (hf : IsIsometry g h f) (hf' : IsIsometry g h f')
    (hr : FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩)
    (hr' : FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f', f'.continuous⟩) :
    f = f' := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hm : IsModel (HalfSpaceModel.coord (n := k + 1)) :=
    ⟨HalfSpaceModel.cosh_dist_coord, HalfSpaceModel.coord_surjective⟩
  set c := HalfSpaceModel.coord (n := k + 1)
  obtain ⟨Φ, hΦ⟩ := exists_isDevelopingCover hm g hgc hg
  obtain ⟨Ψ, hΨ⟩ := exists_isDevelopingCover hm h hhc hh
  obtain ⟨_, _⟩ := IsDevelopingCover.simplyConnectedSpace hm
  obtain ⟨a₀, ha₀⟩ := hm.surjective (hΦ.surjective x).choose
  have hx : Φ (c a₀) = x := by rw [ha₀]; exact (hΦ.surjective x).choose_spec
  subst hx
  let p : C(HalfSpaceModel (k + 1), M) := ⟨fun a => Φ (c a), hΦ.isCoveringMap_comp.continuous⟩
  obtain ⟨γf, hγf⟩ := hr
  obtain ⟨γg, hγg⟩ := hr'
  have hconj : ∀ {z : N} (γ : Path z y) (δ : Path z z) (β : Path y y),
      Path.Homotopic.Quotient.mk β =
        Path.Homotopic.Quotient.mk ((γ.symm.trans δ).trans γ) →
      (δ.trans γ).Homotopic (γ.trans β) := fun {z} γ δ β hβ => by
    refine Path.Homotopic.Quotient.eq.1 ?_
    simp only [Path.Homotopic.Quotient.mk_trans, hβ, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨lf, lg, hlf, hlg, hST⟩ := IsCoveringMap.exists_lifts_comp_eq_of_conj
    (q := fun a => Ψ (c a)) hΨ.isCoveringMap_comp (hΨ.surjective.comp hm.surjective) p
    ⟨f, f.continuous⟩ ⟨f', f'.continuous⟩ a₀ γf γg fun α => by
      obtain ⟨β, hβ⟩ := Quotient.exists_rep
        (FundamentalGroup.toPath (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))))
      exact ⟨β, hconj γf _ β (hβ.trans (congrArg FundamentalGroup.toPath (hγf α))),
        hconj γg _ β (hβ.trans (congrArg FundamentalGroup.toPath (hγg α)))⟩
  obtain ⟨Tf, hTf⟩ := hΦ.exists_isometryEquiv_eq_of_lift hΨ hf lf (congrFun hlf)
  obtain ⟨Tg, hTg⟩ := hΦ.exists_isometryEquiv_eq_of_lift hΨ hf' lg (congrFun hlg)
  have hcomm : ∀ S : HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1),
      (∀ z, Φ (c (S z)) = Φ (c z)) → ∀ z, (Tg⁻¹ * Tf) (S z) = S ((Tg⁻¹ * Tf) z) := by
    intro S hS z
    let T := Tf * S * Tf⁻¹
    have hT : (fun a => Ψ (c a)) ∘ (⟨T, T.continuous⟩ : C(_, _)) = fun a => Ψ (c a) :=
      funext fun w => by
        show Ψ (c (Tf (S (Tf⁻¹ w)))) = Ψ (c w)
        rw [hTf, show Ψ (c (lf (S (Tf⁻¹ w)))) = f (Φ (c (S (Tf⁻¹ w)))) from congrFun hlf _, hS,
          show f (Φ (c (Tf⁻¹ w))) = Ψ (c (lf (Tf⁻¹ w))) from (congrFun hlf _).symm, ← hTf,
          IsometryEquiv.apply_inv_self]
    have h1 := hST ⟨S, S.continuous⟩ (funext hS) ⟨T, T.continuous⟩ hT (funext fun w => by
      show Tf (S (Tf⁻¹ (lf w))) = lf (S w)
      rw [← hTf, ← hTf, IsometryEquiv.inv_apply_self])
    have h2 : Tf (S (Tf⁻¹ (Tg ((Tg⁻¹ * Tf) z)))) = Tg (S ((Tg⁻¹ * Tf) z)) := by
      rw [hTg, hTg]
      exact congrFun h1 ((Tg⁻¹ * Tf) z)
    have h3 : Tg ((Tg⁻¹ * Tf) z) = Tf z := Tg.apply_symm_apply (Tf z)
    rw [h3, IsometryEquiv.inv_apply_self] at h2
    calc (Tg⁻¹ * Tf) (S z) = Tg⁻¹ (Tf (S z)) := rfl
      _ = Tg⁻¹ (Tg (S ((Tg⁻¹ * Tf) z))) := by rw [h2]
      _ = S ((Tg⁻¹ * Tf) z) := IsometryEquiv.inv_apply_self _ _
  have hid := hΦ.apply_eq_of_commute HalfSpaceModel.exists_unit_orthogonal hgv
    (MulAction.exists_smul_eq (HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1)))
    (Tg⁻¹ * Tf) hcomm
  refine Diffeomorph.ext fun z => ?_
  obtain ⟨w, rfl⟩ := (hΦ.surjective.comp hm.surjective) z
  have h1 : Tf w = Tg w := by
    conv_rhs => rw [← hid w]
    exact (Tg.apply_symm_apply _).symm
  show f (Φ (c w)) = f' (Φ (c w))
  rw [← show Ψ (c (lf w)) = f (Φ (c w)) from congrFun hlf w,
    ← show Ψ (c (lg w)) = f' (Φ (c w)) from congrFun hlg w, ← hTf, ← hTg, h1]

end Hyperbolic
