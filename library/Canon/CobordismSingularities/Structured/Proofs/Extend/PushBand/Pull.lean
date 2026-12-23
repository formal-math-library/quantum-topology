import Canon.CobordismSingularities.Reduction.Proofs.StratumMove
import Canon.CobordismSingularities.Structured.Stratum
import Canon.Lemmas.CobordismProgram.Fold.Preimage

/-!
# Families pulled back along one coordinate

A continuous function put in the place of one coordinate of the positions pulls a family of
bordisms back to a family when the preimage is bounded and near each of its points is also the
preimage under a smooth function with nonzero derivative in that coordinate.  This holds inside
the cuts as well, as the direction has no time.  Strata with a structure in a bundle are padded to
make room for a coordinate.

## Main results

* `CobordismSingularities.Extend.exists_pBordSimplex_pull`: the family pulled back and its
  vertical vectors.
* `CobordismSingularities.Extend.exists_witness_ge`: the doubles of a stratum in enough
  coordinates.
-/

open CategoryTheory Bundle HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Extend

section Pull

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- Replacing a coordinate adds a multiple of its unit vector. -/
theorem update_eq_add_single (p : Fin r) (v : Fin r → ℝ) (a : ℝ) :
    Function.update v p a = v + (a - v p) • (Pi.single p 1 : Fin r → ℝ) := by
  funext q
  rcases eq_or_ne q p with rfl | hq <;> simp [*]

/-- The map replacing one coordinate by a smooth function, and its derivative. -/
theorem fderiv_setCoord {ψ : Ambient r d l → ℝ} {e : Ambient r d l} (p : Fin r)
    (hψ : DifferentiableAt ℝ ψ e) (u : Ambient r d l) :
    fderiv ℝ (fun e : Ambient r d l => (Function.update e.1 p (ψ e), e.2)) e u =
      (Function.update u.1 p (fderiv ℝ ψ e u), u.2) := by
  have h := (hasFDerivAt_fst.add ((hψ.hasFDerivAt.sub
    (coordV r d l p).hasFDerivAt).smul_const (Pi.single p 1 : Fin r → ℝ))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := e))
  have he : (fun e : Ambient r d l => (Function.update e.1 p (ψ e), e.2)) = fun e =>
      (e.1 + (ψ e - coordV r d l p e) • (Pi.single p 1 : Fin r → ℝ), e.2) :=
    funext fun e => by rw [coordV_apply, update_eq_add_single]
  rw [he, update_eq_add_single]
  exact congrArg (fun L => L u) h.fderiv

/-- A family pulled back along a continuous function in the place of the coordinate `p` is a
family, when it is bounded and near each point is the preimage under a smooth function with nonzero
derivative in that coordinate; its vertical vectors are those this function sends to vertical
vectors. -/
theorem exists_pBordSimplex_pull (σ : PBordSimplex r n d k l) (p : Fin r) (φ : Total r d l → ℝ)
    (hφ : Continuous φ)
    (hloc : ∀ x : Total r d l, (Function.update x.1 p (φ x), x.2) ∈ σ.M →
      ∃ ψ : Ambient r d l → ℝ, ContDiff ℝ ∞ ψ ∧ ψ x.toAmbient = φ x ∧
        fderiv ℝ ψ x.toAmbient (Pi.single p 1, 0, 0) ≠ 0 ∧
        ∀ᶠ x' in 𝓝 x, (Function.update x'.1 p (φ x'), x'.2) ∈ σ.M ↔
          (Function.update x'.1 p (ψ x'.toAmbient), x'.2) ∈ σ.M)
    (hbd : Bornology.IsBounded (Prod.fst ''
      {x : Total r d l | (Function.update x.1 p (φ x), x.2) ∈ σ.M})) :
    ∃ τ : PBordSimplex r n d k l, τ.I = σ.I ∧
      τ.M = {x | (Function.update x.1 p (φ x), x.2) ∈ σ.M} ∧
      ∀ x : Total r d l, (Function.update x.1 p (φ x), x.2) ∈ σ.M →
        ∀ ψ : Ambient r d l → ℝ, ContDiff ℝ ∞ ψ → ψ x.toAmbient = φ x →
          fderiv ℝ ψ x.toAmbient (Pi.single p 1, 0, 0) ≠ 0 →
          (∀ᶠ x' in 𝓝 x, (Function.update x'.1 p (φ x'), x'.2) ∈ σ.M ↔
            (Function.update x'.1 p (ψ x'.toAmbient), x'.2) ∈ σ.M) →
          ∀ v, v ∈ verticalSpace τ.M x ↔
            (Function.update v.1 p (fderiv ℝ ψ x.toAmbient (v.1, v.2, 0)), v.2) ∈
              verticalSpace σ.M (Function.update x.1 p (φ x), x.2) := by
  let M' : Set (Total r d l) := {x | (Function.update x.1 p (φ x), x.2) ∈ σ.M}
  have hclosed : ∀ x ∈ closure M', x.2 ∈ boxFamily σ.I → x ∈ M' := fun x hx hxb =>
    σ.isClosed _ (((continuous_fst.update p hφ).prodMk continuous_snd).closure_preimage_subset
      σ.M hx) hxb
  have key : ∀ x ∈ M', ∀ ψ : Ambient r d l → ℝ, ContDiff ℝ ∞ ψ → ψ x.toAmbient = φ x →
      fderiv ℝ ψ x.toAmbient (Pi.single p 1, 0, 0) ≠ 0 →
      (∀ᶠ x' in 𝓝 x, (Function.update x'.1 p (φ x'), x'.2) ∈ σ.M ↔
        (Function.update x'.1 p (ψ x'.toAmbient), x'.2) ∈ σ.M) →
      ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (q : Ambient r d l →ₗ[ℝ] G) (T : Submodule ℝ G),
      (∀ u : Ambient r d l, ∀ a, q (Function.update u.1 p a, u.2) = q u) →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) q T
        (Total.toAmbient (Function.update x.1 p (φ x), x.2)) →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' M') q T x.toAmbient ∧
        ∀ v, v ∈ verticalSpace M' x ↔
          (Function.update v.1 p (fderiv ℝ ψ x.toAmbient (v.1, v.2, 0)), v.2) ∈
            verticalSpace σ.M (Function.update x.1 p (φ x), x.2) := by
    intro x hx ψ hψ hψx hne hev G _ _ q T hq hsub
    let Ψ : Ambient r d l → Ambient r d l := fun e => (Function.update e.1 p (ψ e), e.2)
    have hΨs : ContDiff ℝ ∞ Ψ := by
      have h : ContDiff ℝ ∞ fun e : Ambient r d l =>
          (e.1 + (ψ e - coordV r d l p e) • (Pi.single p 1 : Fin r → ℝ), e.2) :=
        (contDiff_fst.add ((hψ.sub (coordV r d l p).contDiff).smul contDiff_const)).prodMk
          contDiff_snd
      rwa [show Ψ = fun e : Ambient r d l =>
          (e.1 + (ψ e - coordV r d l p e) • (Pi.single p 1 : Fin r → ℝ), e.2) from
        funext fun e => Prod.ext (update_eq_add_single p e.1 (ψ e)) rfl]
    have hd := fderiv_setCoord p ((hψ.differentiable (by simp)) x.toAmbient)
    have hΨx : Ψ x.toAmbient = Total.toAmbient (Function.update x.1 p (φ x), x.2) :=
      Prod.ext (congrArg (Function.update x.1 p) hψx) rfl
    have hsup : LinearMap.range (fderiv ℝ Ψ x.toAmbient : Ambient r d l →ₗ[ℝ] Ambient r d l) ⊔
        (tangentSpace (Total.toAmbient '' σ.M) (Ψ x.toAmbient) ⊓ LinearMap.ker q) = ⊤ := by
      refine eq_top_iff.2 fun e _ => Submodule.mem_sup_left
        ⟨e + ((e.1 p - fderiv ℝ ψ x.toAmbient e) /
          fderiv ℝ ψ x.toAmbient (Pi.single p 1, 0, 0)) •
            ((Pi.single p 1, 0, 0) : Ambient r d l), ?_⟩
      rw [ContinuousLinearMap.coe_coe, hd, map_add, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hne, add_sub_cancel]
      refine Prod.ext (funext fun i => ?_) (by simp)
      rcases eq_or_ne i p with rfl | hi <;> simp [*]
    obtain ⟨s, hs, hsev⟩ :=
      Filter.mem_comap.1 (Total.isInducing_toAmbient.nhds_eq_comap x ▸ hev)
    obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 hs
    have heq : Ψ ⁻¹' (Total.toAmbient '' σ.M) ∩ O = Total.toAmbient '' M' ∩ O := by
      ext e
      refine and_congr_left fun heO => ⟨?_, ?_⟩
      · rintro ⟨y, hy, hye⟩
        let x' : Total r d l := (e.1, y.2)
        have hx' : x'.toAmbient = e := Prod.ext rfl (congrArg Prod.snd hye :)
        refine ⟨x', (hsev (hOs (hx'.symm ▸ heO) : x'.toAmbient ∈ s)).2 ?_, hx'⟩
        rw [hx', show ((Function.update x'.1 p (ψ e), x'.2) : Total r d l) = y from
          Prod.ext (congrArg (fun z : Ambient r d l => z.1) hye :).symm rfl]
        exact hy
      · rintro ⟨x', hx', rfl⟩
        exact ⟨_, (hsev (hOs heO : x'.toAmbient ∈ s)).1 hx', rfl⟩
    have h := CobordismProgram.isSubmersiveOnAt_preimage_of_sup_eq_top isOpen_univ trivial
      hΨs.contDiffOn (fun e => by rw [hd, hq]) hsup (h := hΨx.symm ▸ hsub)
    refine ⟨h.1.congr_inter hO hxO heq, fun v => ?_⟩
    rw [verticalSpace, verticalSpace, Submodule.mem_comap, Submodule.mem_comap,
      ← tangentSpace_inter_of_isOpen hO hxO, ← heq, tangentSpace_inter_of_isOpen hO hxO, h.2,
      Submodule.mem_comap, hΨx]
    show fderiv ℝ Ψ x.toAmbient (v.1, v.2, 0) ∈ _ ↔ _
    rw [hd]
    rfl
  refine ⟨{ I := σ.I
            M := M'
            subset_box := fun x hx => σ.subset_box (Function.update x.1 p (φ x), x.2) hx
            isBounded := hbd
            isClosed := hclosed
            proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbd hclosed hK hKc
            submersion := fun x hx => by
              obtain ⟨ψ, h1, h2, h3, h4⟩ := hloc x hx
              exact (key x hx ψ h1 h2 h3 h4 (simplexProj r d l) _ (fun _ _ => rfl)
                (σ.submersion _ hx)).1
            cut_submersive := fun i j x hx ha hb => by
              obtain ⟨ψ, h1, h2, h3, h4⟩ := hloc x hx
              exact (key x hx ψ h1 h2 h3 h4 (cutProj r d l i) _ (fun _ _ => rfl)
                (σ.cut_submersive i j _ hx ha hb)).1 },
    rfl, rfl, fun x hx ψ h1 h2 h3 h4 =>
      (key x hx ψ h1 h2 h3 h4 (simplexProj r d l) _ (fun _ _ => rfl) (σ.submersion _ hx)).2⟩

end Pull

/-! ### Padding -/

variable {n j c l m N : ℕ} {K : Fin n → ℕ} {B : Type} {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]

/-- The doubles of a stratum may be taken in any larger space of positions. -/
theorem exists_witness_ge {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (N : ℕ) :
    ∃ (r : ℕ) (σ : Fin m → PBordSimplex r (n - j) n K l), N ≤ r ∧
      Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
      ∀ β, (σ β).I = I ∧ IsWallSymmetric (σ β).M c ∧ IsBundleGraph (σ β) c (G β) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  have hr : r ≤ max r N := le_max_left r N
  choose τ hI hM hV using fun β => Reduction.exists_pBordSimplex_pad (σ β) hr
  let ι : Total r n l → Total (max r N) n l := fun x => (Reduction.pad r _ x.1, x.2)
  let ρ : (Fin (max r N) → ℝ) → Fin r → ℝ := fun v i => v (i.castLE hr)
  have hρ : ∀ v, ρ (Reduction.pad r (max r N) v) = v := fun v =>
    funext fun i => by simp [ρ, Reduction.pad]
  have hι : Function.Injective ι := fun x y e => Prod.ext
    ((hρ x.1).symm.trans ((congrArg (fun q => ρ q.1) e).trans (hρ y.1)))
    (congrArg (fun q : Total (max r N) n l => q.2) e)
  refine ⟨max r N, τ, le_max_right r N, fun β β' hne => ?_, fun β => ⟨(hI β).trans (hσ β).1, ?_,
    ?_⟩⟩
  · change Disjoint (τ β).M (τ β').M
    rw [hM, hM]
    exact (Set.disjoint_image_iff hι).2 (hdisj hne)
  · intro y hy q hq
    rw [hM] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases hqr : (q : ℕ) < r
    · refine ⟨_, (hσ β).2.1 x hx ⟨q, hqr⟩ hq, Prod.ext (funext fun i => ?_) rfl⟩
      rcases eq_or_ne i q with rfl | hi
      · simp [Reduction.pad, hqr]
      · by_cases hir : (i : ℕ) < r
        · simp [Reduction.pad, hir, hi, Fin.val_ne_of_ne hi]
        · simp [Reduction.pad, hir, hi]
    · refine ⟨x, hx, Prod.ext ?_ rfl⟩
      rw [show -(Reduction.pad r (max r N) x.1 q) = Reduction.pad r (max r N) x.1 q by
        simp [Reduction.pad, hqr]]
      exact (Function.update_eq_self ..).symm
  obtain ⟨-, -, F, hF, hlin, hG⟩ := hσ β
  have hback : ∀ q : cornerBundle (τ β).M c,
      (((ρ q.1.1.1, q.1.1.2), (ρ q.1.2.1, q.1.2.2)) :
        Total r n l × ((Fin r → ℝ) × (Fin n → ℝ))) ∈ cornerBundle (σ β).M c ∧
      q.1.1 = ι (ρ q.1.1.1, q.1.1.2) ∧
      q.1.2 = (Reduction.pad r _ (ρ q.1.2.1), q.1.2.2) := by
    intro q
    obtain ⟨x, hx, hxq⟩ := (Set.ext_iff.1 (hM β) q.1.1).1 q.2.1.1
    have hv : q.1.2 ∈ (verticalSpace (τ β).M (Reduction.pad r _ x.1, x.2) :
        Set ((Fin (max r N) → ℝ) × (Fin n → ℝ))) := by
      rw [show ((Reduction.pad r _ x.1, x.2) : Total (max r N) n l) = q.1.1 from hxq]
      exact q.2.1.2
    rw [hV β x hx] at hv
    obtain ⟨u, hu, huq⟩ := hv
    have hx' : ((ρ q.1.1.1, q.1.1.2) : Total r n l) = x := by rw [← hxq, hρ]
    have hu' : (ρ q.1.2.1, q.1.2.2) = u := by rw [← huq, hρ]
    refine ⟨⟨⟨hx' ▸ hx, ?_⟩, fun i hi => q.2.2 (i.castLE hr) hi⟩, ?_, ?_⟩
    · simp only [hu', hx']
      exact hu
    · rw [hx']
      exact hxq.symm
    · rw [show ρ q.1.2.1 = u.1 from congrArg Prod.fst hu']
      exact huq.symm.trans (Prod.ext rfl (congrArg Prod.snd hu'.symm :))
  have hρc : Continuous ρ := continuous_pi fun i => continuous_apply _
  refine ⟨fun q => F ⟨_, (hback q).1⟩, hF.comp (Continuous.subtype_mk ?_ _),
    fun y hy hpos => ?_, ?_⟩
  · exact (((hρc.comp continuous_fst).prodMk continuous_snd).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (((hρc.comp continuous_fst).prodMk continuous_snd).comp
        (continuous_snd.comp continuous_subtype_val))
  · have hm := hy
    rw [hM] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    have hx' : ((ρ (Reduction.pad r _ x.1), x.2) : Total r n l) = x := by rw [hρ]
    obtain ⟨a, e, he⟩ := hlin x hx fun i hi => by
      have := hpos (i.castLE hr) hi
      rw [← congrFun (hρ x.1) i]
      exact this
    let L : ((Fin r → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin (max r N) → ℝ) × (Fin n → ℝ) :=
      LinearMap.prodMap (Reduction.pad r (max r N)).toLinearMap LinearMap.id
    have hL : Function.Injective L := fun u w huw => Prod.ext
      ((hρ u.1).symm.trans ((congrArg (fun q => ρ q.1) huw).trans (hρ w.1)))
      (congrArg (fun q : (Fin (max r N) → ℝ) × (Fin n → ℝ) => q.2) huw)
    have hmap : verticalSpace (τ β).M (ι x) = (verticalSpace (σ β).M x).map L :=
      SetLike.coe_injective ((hV β x hx).trans rfl)
    let g := ((Submodule.equivMapOfInjective L hL (verticalSpace (σ β).M x)).trans
      (LinearEquiv.ofEq _ _ hmap.symm))
    refine ⟨a, g.symm.trans e, fun q hq => ?_⟩
    have hq' : ((ρ q.1.1.1, q.1.1.2) : Total r n l) = x := by rw [hq]; exact hx'
    show F ⟨_, (hback q).1⟩ = _
    rw [he ⟨_, (hback q).1⟩ hq']
    refine congrArg (fun u => (⟨a, e u⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E))
      (g.injective (Subtype.ext ?_))
    refine Eq.trans ?_ (congrArg Subtype.val (g.apply_symm_apply _)).symm
    exact (hback q).2.2.symm
  · rw [hG]
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      have hv : ((Reduction.pad r (max r N) q.1.2.1, q.1.2.2) :
          (Fin (max r N) → ℝ) × (Fin n → ℝ)) ∈ verticalSpace (τ β).M (ι q.1.1) := by
        rw [← SetLike.mem_coe, hV β _ q.2.1.1]
        exact ⟨_, q.2.1.2, rfl⟩
      refine ⟨⟨(ι q.1.1, (Reduction.pad r _ q.1.2.1, q.1.2.2)),
        ⟨(hM β).symm ▸ Set.mem_image_of_mem ι q.2.1.1, hv⟩, fun i hi => ?_⟩, ?_⟩
      · show 0 ≤ Reduction.pad r (max r N) q.1.1.1 i
        by_cases hir : (i : ℕ) < r
        · simpa [Reduction.pad, hir] using q.2.2 ⟨i, hir⟩ hi
        · simp [Reduction.pad, hir]
      · refine Prod.ext (Prod.ext (Prod.ext (Reduction.extendZero_pad hr _) rfl)
          (Prod.ext (Reduction.extendZero_pad hr _) rfl)) ?_
        exact congrArg F (Subtype.ext (Prod.ext (Prod.ext (hρ _) rfl) (Prod.ext (hρ _) rfl)))
    · rintro ⟨q, rfl⟩
      obtain ⟨hq, hq1, hq2⟩ := hback q
      refine ⟨⟨_, hq⟩, Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl⟩
      · show extendZero r (ρ q.1.1.1) = extendZero (max r N) q.1.1.1
        rw [show q.1.1.1 = Reduction.pad r _ (ρ q.1.1.1) from congrArg Prod.fst hq1,
          Reduction.extendZero_pad hr, hρ]
      · show extendZero r (ρ q.1.2.1) = extendZero (max r N) q.1.2.1
        rw [show q.1.2.1 = Reduction.pad r _ (ρ q.1.2.1) from congrArg Prod.fst hq2,
          Reduction.extendZero_pad hr, hρ]

end CobordismSingularities.Extend
