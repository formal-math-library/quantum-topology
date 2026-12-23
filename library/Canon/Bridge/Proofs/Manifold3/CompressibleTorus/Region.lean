/-
A compressible torus of an irreducible 3-manifold bounds a solid torus, or a region in a cell
which can be exchanged for a solid torus.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Exchange
import Canon.Manifold3.TorusDecomposition.Proofs.CompressedTorus
import Mathlib.Topology.Homotopy.Basic

/-!
# The region cut off by a compressible torus

A bicollared torus in an irreducible 3-manifold that is not injective on fundamental groups bounds
a solid torus, or cuts off an open set `U` inside a cell such that the rest of the manifold embeds
again, by a map homotopic to the inclusion, with a solid torus as what is left.

## Main results

* `Manifold3.CompressibleTorus.exists_tube_or_region`
* `Manifold3.CompressibleTorus.isOpenEmbedding_collar`
* `Manifold3.CompressibleTorus.isOpen_image`
-/

noncomputable section

open Set Metric Topology Function
open Canon (SolidTorus IsTube)

namespace Manifold3.CompressibleTorus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- A continuous injective map of the product of the torus and the line into a 3-manifold is an
open embedding. -/
theorem isOpenEmbedding_collar {f : Canon.Torus × ℝ → X} (hf : Continuous f) (hinj : Injective f) :
    IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hinj fun U hU => isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨⟨⟨a, b⟩, t⟩, hz, rfl⟩
  let q : (ℝ × ℝ) × ℝ → Canon.Torus × ℝ := fun p => ((Circle.exp p.1.1, Circle.exp p.1.2), p.2)
  have hq : Continuous q := by fun_prop
  let I : Circle → Set ℝ := fun z => Ioo (Complex.arg z - Real.pi) (Complex.arg z + Real.pi)
  have hexp : ∀ z, InjOn Circle.exp (I z) := fun z r hr s hs h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h0 : |(m : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [hr.1, hr.2, hs.1, hs.2, Real.pi_pos]
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h0 : |m| < 1)] at hm
    simpa using hm
  let W : Set ((ℝ × ℝ) × ℝ) := (I a ×ˢ I b) ×ˢ univ
  have hW : InjOn q W := fun p hp p' hp' h => by
    simp only [q, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (hexp a hp.1.1 hp'.1.1 h.1.1) (hexp b hp.1.2 hp'.1.2 h.1.2)) h.2
  have hI : ∀ z : Circle, Complex.arg z ∈ I z := fun z =>
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨(f ∘ q) '' (W ∩ q ⁻¹' U), ?_, Canon.isOpen_image_of_injOn_of_chartedSpace (n := 3)
      (by simp) ((((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ)).inter (hU.preimage hq))
      (hf.comp hq).continuousOn (hinj.comp_injOn (hW.mono inter_subset_left)),
    ((Complex.arg a, Complex.arg b), t), ⟨⟨⟨hI a, hI b⟩, trivial⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨q p, hp.2, rfl⟩
  · simpa [q, Circle.exp_arg] using hz
  · simp [q, Circle.exp_arg]

/-- A map of a 3-manifold to itself takes open sets on which it is continuous and injective to
open sets. -/
theorem isOpen_image {j : X → X} {O : Set X} (hO : IsOpen O) (hj : ContinuousOn j O)
    (hji : InjOn j O) : IsOpen (j '' O) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  let χ := chartAt (EuclideanSpace ℝ (Fin 3)) x
  refine ⟨(j ∘ χ.symm) '' (χ '' (χ.source ∩ O)), ?_, Canon.isOpen_image_of_injOn_of_chartedSpace
    (n := 3) (by simp) (χ.isOpen_image_of_subset_source (χ.open_source.inter hO) inter_subset_left)
    (hj.comp (χ.continuousOn_symm.mono (image_subset_iff.2 fun y hy => χ.map_source hy.1)) ?_) ?_,
    χ x, mem_image_of_mem χ ⟨mem_chart_source _ _, hx⟩,
    congrArg j (χ.left_inv (mem_chart_source _ _))⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy.2, by simp [χ.left_inv hy.1]⟩
  · rintro _ ⟨y, hy, rfl⟩
    simpa [χ.left_inv hy.1] using hy.2
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    simp only [comp_apply, χ.left_inv hy.1, χ.left_inv hz.1] at h
    rw [hji hy.2 hz.2 h]

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {e : Canon.Torus × ℝ → M}

/-- A bicollared torus in an irreducible 3-manifold that is not injective on fundamental groups
bounds a solid torus, or a region `U` in a cell, off which the manifold embeds again by a map
homotopic to the inclusion with a solid torus as what is left. -/
theorem exists_tube_or_region (hirr : Manifold3.IsIrreducible M) (he : IsOpenEmbedding e)
    (x₀ : Canon.Torus) (hinj : ¬ Injective (FundamentalGroup.map
      (⟨fun x => e (x, 0), by fun_prop⟩ : C(Canon.Torus, M)) x₀)) :
    (∃ σ : SolidTorus → M, IsTube σ ∧
      σ '' range SolidTorus.boundaryMap = range fun x => e (x, 0)) ∨
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (R : ℝ) (U : Set M) (j : C(↥Uᶜ, M)) (σ : SolidTorus → M),
      IsOpenEmbedding φ ∧ IsOpen U ∧ U.Nonempty ∧ closure U ⊆ φ '' closedBall 0 R ∧
      frontier U ⊆ range (fun x => e (x, 0)) ∧ (∀ x, e (x, 0) ∉ U) ∧ Injective j ∧
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Uᶜ, M)).Homotopic j ∧ IsTube σ ∧
      range j ∪ range σ = univ ∧
      range j ∩ range σ = j '' (Subtype.val ⁻¹' range fun x => e (x, 0)) ∧
      σ '' range SolidTorus.boundaryMap = j '' (Subtype.val ⁻¹' range fun x => e (x, 0)) := by
  classical
  rcases NormalSurfaces.CompressedTorus.exists_tube_or_ball hirr he x₀ hinj with h | ⟨φ, hφ, hφT⟩
  · exact Or.inl h
  obtain ⟨h, hh, h0, -, -, hhφ⟩ := exists_shrink he hφ.isOpen_range fun x =>
    image_subset_range _ _ (hφT (mem_range_self x))
  choose θ hθ using hhφ
  have hθo : IsOpenEmbedding θ := by
    refine IsOpenEmbedding.of_comp _ hφ ?_
    rw [show φ ∘ θ = fun p => e (p.1, h p.2) from funext hθ]
    exact hh
  have hlev : ∀ x, φ (θ (x, 0)) = e (x, 0) := fun x => (hθ (x, 0)).trans (by simp only [h0])
  have hlev' : φ '' (range fun x => θ (x, 0)) = range fun x => e (x, 0) := by
    rw [← range_comp']
    simp only [hlev]
  rcases exists_tube_or_exchange hθo with ⟨τ, hτ, hτb⟩ |
    ⟨R, Y, g, σ, hR, hY, hYfr, hYlev, hYne, hYR, hgc, hgi, hgid, hσ, hσR, hun, hint, hσb⟩
  · obtain ⟨f, hf, hfτ⟩ := id hτ
    refine Or.inl ⟨φ ∘ τ, ⟨φ ∘ f, hφ.comp hf, fun p => congrArg φ (hfτ p)⟩, ?_⟩
    rw [image_comp, hτb, hlev']
  let U := φ '' Yᶜ
  have hU : IsOpen U := hφ.isOpenMap _ hY.isOpen_compl
  have hUR : U ⊆ φ '' closedBall 0 R := image_mono (hYR.trans ball_subset_closedBall)
  have hBc : IsClosed (φ '' closedBall 0 R) :=
    ((isCompact_closedBall 0 R).image hφ.continuous).isClosed
  -- the map off the region, and the straight homotopy to it
  let J : ℝ → M → M := fun s => Function.extend φ (fun x => φ ((1 - s) • x + s • g x)) id
  have hJφ : ∀ s x, J s (φ x) = φ ((1 - s) • x + s • g x) := fun s x =>
    hφ.injective.extend_apply _ _ x
  have hJid : ∀ s y, y ∉ φ '' ball 0 R → J s y = y := by
    intro s y hy
    rcases em (y ∈ range φ) with ⟨x, rfl⟩ | h
    · rw [hJφ, hgid x (not_lt.1 fun h => hy ⟨x, mem_ball_zero_iff.2 h, rfl⟩), ← add_smul,
        sub_add_cancel, one_smul]
    · exact Function.extend_apply' _ _ y h
  have hJc : ContinuousOn (fun p : ℝ × M => J p.1 p.2) (univ ×ˢ Uᶜ) := by
    have hA : IsClosed (φ '' (Y ∩ closedBall 0 R)) :=
      (((isCompact_closedBall 0 R).inter_left hY).image hφ.continuous).isClosed
    have hB : IsClosed (φ '' ball 0 R)ᶜ := (hφ.isOpenMap _ isOpen_ball).isClosed_compl
    refine ContinuousOn.mono (s := univ ×ˢ (φ '' (Y ∩ closedBall 0 R)) ∪
        univ ×ˢ (φ '' ball 0 R)ᶜ) ?_ ?_
    · refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hA) (isClosed_univ.prod hB)
      · let ψ := hφ.toOpenPartialHomeomorph φ
        have hψ : ContinuousOn (fun p : ℝ × M => ψ.symm p.2)
            (univ ×ˢ (φ '' (Y ∩ closedBall 0 R))) :=
          ψ.continuousOn_symm.comp continuousOn_snd fun p hp => by
            simpa [ψ] using image_subset_range _ _ hp.2
        have hψY : MapsTo (fun p : ℝ × M => ψ.symm p.2)
            (univ ×ˢ (φ '' (Y ∩ closedBall 0 R))) Y := by
          rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
          simpa [ψ, hφ.toOpenPartialHomeomorph_left_inv] using hx.1
        refine (hφ.continuous.comp_continuousOn
          ((((continuousOn_const (c := (1 : ℝ))).sub continuousOn_fst).smul
          hψ).add (continuousOn_fst.smul (hgc.comp hψ hψY)))).congr ?_
        rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
        simp [hJφ, ψ, hφ.toOpenPartialHomeomorph_left_inv]
      · exact continuousOn_snd.congr fun p hp => hJid _ _ hp.2
    · rintro ⟨s, y⟩ ⟨-, hy⟩
      rcases em (y ∈ φ '' ball 0 R) with ⟨x, hx, rfl⟩ | h
      · exact Or.inl ⟨trivial, x, ⟨by_contra fun hxY => hy ⟨x, hxY, rfl⟩,
          ball_subset_closedBall hx⟩, rfl⟩
      · exact Or.inr ⟨trivial, h⟩
  have hj1 : ∀ x, J 1 (φ x) = φ (g x) := fun x => by simp [hJφ]
  have hJout : ∀ y, y ∉ range φ → J 1 y = y := fun y hy => Function.extend_apply' _ _ y hy
  have hinY : ∀ x, φ x ∈ Uᶜ → x ∈ Y := fun x hx => by_contra fun h => hx ⟨x, h, rfl⟩
  let j : C(↥Uᶜ, M) := ⟨fun y => J 1 y,
    hJc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun y => ⟨trivial, y.2⟩⟩
  have hlevU : ∀ x, e (x, 0) ∉ U := fun x ⟨y, hy, hyx⟩ => by
    rw [← hlev x] at hyx
    exact hy (hφ.injective hyx ▸ hYlev (mem_range_self x))
  have himage : j '' (Subtype.val ⁻¹' range fun x => e (x, 0)) =
      φ '' (g '' range fun x => θ (x, 0)) := by
    ext y
    constructor
    · rintro ⟨⟨_, hy⟩, ⟨x, rfl⟩, rfl⟩
      exact ⟨g (θ (x, 0)), mem_image_of_mem g (mem_range_self x),
        (hj1 _).symm.trans (congrArg (J 1) (hlev x))⟩
    · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨e (x, 0), hlevU x⟩, mem_range_self x,
        (congrArg (J 1) (hlev x)).symm.trans (hj1 _)⟩
  refine Or.inr ⟨φ, R, U, j, φ ∘ σ, hφ, hU, hYne.image φ, closure_minimal hUR hBc, ?_, hlevU,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hU.frontier_eq] at hy
    obtain ⟨x, -, rfl⟩ := closure_minimal hUR hBc hy.1
    have hx : x ∈ closure Yᶜ := by
      have := hy.1
      rw [← mem_preimage, hφ.isOpenMap.preimage_closure_eq_closure_preimage hφ.continuous] at this
      rwa [preimage_image_eq _ hφ.injective] at this
    obtain ⟨z, hz⟩ := hYfr (show x ∈ frontier Y by
      rw [← frontier_compl]
      exact ⟨hx, fun hi => hy.2 ⟨x, interior_subset hi, rfl⟩⟩)
    exact ⟨z, (hlev z).symm.trans (congrArg φ hz)⟩
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
    refine Subtype.ext ?_
    show y = y'
    change J 1 y = J 1 y' at h
    rcases em (y ∈ range φ) with ⟨x, rfl⟩ | hx <;> rcases em (y' ∈ range φ) with ⟨x', rfl⟩ | hx'
    · rw [hj1, hj1] at h
      rw [hgi (hinY x hy) (hinY x' hy') (hφ.injective h)]
    · rw [hj1, hJout _ hx'] at h
      exact absurd (h ▸ mem_range_self _) hx'
    · rw [hj1, hJout _ hx] at h
      exact absurd (h.symm ▸ mem_range_self _) hx
    · rwa [hJout _ hx, hJout _ hx'] at h
  · refine ⟨⟨⟨fun p : unitInterval × ↥Uᶜ => J p.1 p.2, hJc.comp_continuous
      (by fun_prop : Continuous fun p : unitInterval × ↥Uᶜ => ((p.1 : ℝ), (p.2 : M)))
      fun p => ⟨trivial, p.2.2⟩⟩, fun y => ?_, fun y => rfl⟩⟩
    show J 0 y = y
    rcases em ((y : M) ∈ range φ) with ⟨x, hx⟩ | hx
    · rw [← hx, hJφ]
      simp
    · exact Function.extend_apply' _ _ _ hx
  · obtain ⟨f, hf, hfσ⟩ := hσ
    exact ⟨φ ∘ f, hφ.comp hf, fun p => congrArg φ (hfσ p)⟩
  · refine eq_univ_of_forall fun y => ?_
    rcases em (y ∈ range φ) with ⟨x, rfl⟩ | hy
    · rcases hun.symm ▸ mem_univ x with ⟨z, hz, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨⟨φ z, fun ⟨w, hw, hwz⟩ => hw (hφ.injective hwz ▸ hz)⟩, hj1 z⟩
      · exact Or.inr (mem_range_self q)
    · exact Or.inl ⟨⟨y, fun hyU => hy (image_subset_range _ _ hyU)⟩, hJout y hy⟩
  · rw [himage, ← hint]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨y, hy⟩, rfl⟩, q, hq⟩
      rcases em (y ∈ range φ) with ⟨x, rfl⟩ | hx
      · refine ⟨g x, ⟨mem_image_of_mem g (hinY x hy), q, ?_⟩, (hj1 x).symm⟩
        exact hφ.injective (hq.trans (hj1 x))
      · exact absurd ⟨σ q, hq.trans (hJout y hx)⟩ hx
    · rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, q, hq⟩, rfl⟩
      exact ⟨⟨⟨φ z, fun ⟨w, hw, hwz⟩ => hw (hφ.injective hwz ▸ hz)⟩, hj1 z⟩,
        ⟨q, congrArg φ hq⟩⟩
  · rw [himage, image_comp, hσb]

end

end Manifold3.CompressibleTorus
