/-
Twisted cylinders act by signs in gl₂ Khovanov–Rozansky homology.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.CobordismMap
import Canon.Lemmas.Lasagna.CableBraid.Parity
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Lasagna.Twist.Base.Rescale
import Canon.Lemmas.Lasagna.Twist.Base.Transport
import Canon.Lemmas.Lasagna.Twist.Shells.OfCollars
import Canon.Lemmas.Lasagna.Twist.ToRecord
import Canon.Models.LasagnaBall.Radial

/-!
# Twisted cylinders act by signs

It suffices to look at cylinders of radius `1/2`.  Over the vertical mirror of a drawn link such
a cylinder is a shell of the product cobordism, whose Khovanov map is the identity up to a sign.
The signs pass along isotopies of the sphere, and so does nonvanishing, which holds as some
Khovanov group has odd rank.

## Main results

* `Lasagna.Theory.ActsBySigns.of_isMappedTo`: transport.
* `Lasagna.Theory.IsKhRTwo.actsBySigns`: cylinders act by signs.
* `Lasagna.Theory.IsKhRTwo.exists_space_ne_zero`: the groups are not zero.
-/

open BarNatan Bundle CategoryTheory
open scoped Manifold ContDiff DirectSum TensorProduct
open Metric Set

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {K : SphereLink}

/-- A cylinder moves no bidegree. -/
theorem Diagram.IsCylinder.degree_eq {E : Diagram (fun _ : Unit => K) K} (hE : E.IsCylinder)
    (M : ℕ) (p : ℤ × ℤ) : E.surface.degree M (fun _ : Unit => p) = p := by
  obtain ⟨r, h0, h1, -, hc⟩ := hE
  obtain ⟨E₀, hE₀, hb₀⟩ := Diagram.exists_isRadial K h0 h1
  obtain ⟨r', -, -, hb', hc', -⟩ := id hE₀
  obtain rfl : r' = r := by
    have hmem : (EuclideanSpace.single 0 1 : E4) ∈ closedBall (0 : E4) 1 := by simp
    exact smul_left_injective ℝ (by simp : (EuclideanSpace.single 0 1 : E4) ≠ 0)
      ((hb' _ hmem).symm.trans (hb₀ _ hmem))
  have hχ := ShiftedTheory.eulerCharacteristic_of_isRadial hE₀
  rw [hc'.trans hc.symm] at hχ
  simp [Surface.degree, hχ]

/-- The shell over the cylinder over a link of space is the cone over its vertical mirror. -/
theorem shellPoint_image_cylinder {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hK : IsVerticalMirror K L) :
    shellPoint '' (Knot.LinkCobordism.cylinder L).surface = K.cone (1 / 2) := by
  ext y
  constructor
  · rintro ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩
    exact ⟨_, (stereoInv_mirrorMap_mem_iff hK x).2 hx, (1 + τ) / 2,
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩
  · rintro ⟨p, hp, t, ht, rfl⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ L.carrier, Knot.stereoInv (Knot.mirrorMap x) = p := by
      rw [OrientedFramedLink.carrier, hK.1] at hp
      obtain ⟨_, ⟨i, s, a, -, rfl⟩, rfl⟩ := hp
      exact ⟨L i s, mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩
    refine ⟨(x, 2 * t - 1), ⟨hx, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [shellPoint]
    congr 1
    ring

namespace Theory

/-- Cylinders act by signs over the image of a link under the end of an isotopy of the sphere,
if they do over the link. -/
theorem ActsBySigns.of_isMappedTo {A : Theory.{v} R N} {K' : SphereLink}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : A.ActsBySigns K) (hi : Manifold.IsSmoothlyIsotopicRefl g) (hK : K.IsMappedTo g K') :
    A.ActsBySigns K' := by
  intro E' hE'
  obtain ⟨E, Φ, hE, hΦo, hball, hΦ, hc⟩ := hE'.exists_carried hi hK
  obtain ⟨s, hs, hsE⟩ := h E hE
  refine ⟨s, hs, fun d z => ?_⟩
  have hg := preserves_of_isotopicRefl hi
  let τ := A.transport g hg K K' hK
  have key := A.evaluate_natural' E E' Φ (Equiv.refl Unit) (fun _ => g) g hc hΦo hball hΦ hg hK
    (fun _ => d) (fun _ => d) (fun _ => (τ d).symm z) (fun _ => z) fun _ => by simp [τ]
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  refine key.trans ?_
  have e := congrArg (DirectSum.lmap fun p => (τ p).toLinearMap) (hsE d ((τ d).symm z))
  rw [map_smul, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, DirectSum.lmap_lof,
    DirectSum.lmap_lof] at e
  rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R]
  exact e.trans (congrArg (s • ·) (congrArg _ ((τ d).apply_symm_apply z)))

variable {k : Type} [CommRing k] [Module.Flat ℤ k] {A : Theory.{0} k 2}

/-- **Vertical mirrors.**  Over the vertical mirror of a drawn link every cylinder acts by a
sign. -/
theorem IsKhRTwo.actsBySigns_of_isVerticalMirror (hA : A.IsKhRTwo) (X : DrawnRecord)
    (hK : IsVerticalMirror K X.link) : A.ActsBySigns K := by
  refine A.actsBySigns_of_radius one_half_pos one_half_lt_one fun E' hb hc => ?_
  have hE' : E'.IsCylinder := ⟨1 / 2, one_half_pos, one_half_lt_one, hb, hc⟩
  have hS : E'.IsShellOf (Knot.LinkCobordism.cylinder X.link) :=
    ⟨hb, hc.trans (shellPoint_image_cylinder hK).symm⟩
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, he⟩ := hA.shellLaw so
  obtain ⟨m, J, hm, hJ⟩ := DrawnRecord.exists_movie (Knot.LinkCobordism.cylinder X.link)
  obtain ⟨t, ht, htE⟩ := he _ _ _ _ X.shows' X.shows' K K hK hK _ _ m J E' hJ hm (.refl _) hS
  obtain ⟨α, hα⟩ := DrawnRecord.exists_sign_khMap so hm (.refl _)
  obtain ⟨β, hβ⟩ := DrawnRecord.exists_sign_khMap_of_cylinder so (X := X) (.refl _)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ∀ r, m.homologyMap khFunctor so r = (ε : ℤ) • 𝟙 _ :=
    ⟨α * β, fun r => by
      simpa only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] using
        congrArg ((α : ℤ) • ·) ((hα r).symm.trans (hβ r))⟩
  refine ⟨t * ((ε : ℤ) : k), ?_, fun p x => ?_⟩
  · rcases ht with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have key : ∀ q, q = p → ∀ y : A.space K q,
      DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so X.diagram h) q.1
          (e _ X.frame X.shows' K hK q y).val =
        (t * ((ε : ℤ) : k)) • DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so X.diagram h) p.1
          (e _ X.frame X.shows' K hK p x).val →
      DirectSum.of (fun q => A.space K q) q y =
        (t * ((ε : ℤ) : k)) • DirectSum.of (fun q => A.space K q) p x := by
    intro q hq y hy
    subst hq
    rw [← map_smul] at hy
    obtain rfl : y = (t * ((ε : ℤ) : k)) • x := (e _ X.frame X.shows' K hK _).injective
      (Subtype.ext (by simpa using DirectSum.of_injective _ hy))
    exact map_smul (DirectSum.lof k _ (fun q => A.space K q) _) _ x
  refine key _ (hE'.degree_eq 2 p) _ ((htE p x).trans ?_)
  have hz : ∀ z : k ⊗[ℤ] khTotal so X.diagram p.1,
      (m.homologyMap khFunctor so p.1).hom.baseChange k z = ((ε : ℤ) : k) • z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [LinearMap.baseChange_tmul, hε]
      exact (map_zsmul ((TensorProduct.mk ℤ k (khTotal so X.diagram p.1)) a) (ε : ℤ) v).trans
        (Int.cast_smul_eq_zsmul k (ε : ℤ) _).symm
    | add u v hu hv => rw [map_add, hu, hv, smul_add]
  rw [hz, map_smul, smul_smul]

/-- **Cylinders act by signs**, over every framed link and with every framing. -/
theorem IsKhRTwo.actsBySigns (hA : A.IsKhRTwo) (K : SphereLink) : A.ActsBySigns K := by
  obtain ⟨g, D, F, K₁, hg, hF, hv, hmap⟩ := exists_isotopic_verticalMirror K
  exact (hA.actsBySigns_of_isVerticalMirror ⟨D, F, hF⟩ hv).of_isMappedTo hg.symm hmap.symm

/-- The homology of a vertical mirror is not zero. -/
theorem IsKhRTwo.exists_space_ne_zero_of_isVerticalMirror [Nontrivial k] (hA : A.IsKhRTwo)
    (X : DrawnRecord) (hK : IsVerticalMirror K X.link) : ∃ p, ∃ x : A.space K p, x ≠ 0 := by
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, -⟩ := hA.shellLaw so
  obtain ⟨p, hodd⟩ := exists_odd_finrank_khRTwoPart so X.diagram X.frame
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℤ)
    (M := khRTwoPart so X.diagram p) (Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hodd)
  let z : (khRTwoPart so X.diagram p).baseChange k :=
    ⟨1 ⊗ₜ (v 0 : khTotal so X.diagram p.1), Submodule.tmul_mem_baseChange_of_mem 1 (v 0).2⟩
  refine ⟨p, (e _ X.frame X.shows' K hK p).symm z, fun h => ?_⟩
  have hz : z = 0 := (e _ X.frame X.shows' K hK p).symm.map_eq_zero_iff.1 h
  have hz' : (1 : k) ⊗ₜ[ℤ] (v 0 : khTotal so X.diagram p.1) = 0 := congrArg Subtype.val hz
  let ψ : ℤ →ₗ[ℤ] khTotal so X.diagram p.1 :=
    LinearMap.toSpanSingleton ℤ _ (v 0 : khTotal so X.diagram p.1)
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun n hn => by
    rw [LinearMap.toSpanSingleton_apply] at hn
    have h0 : n • v 0 = 0 := Subtype.ext ((AddSubgroupClass.coe_zsmul _ _).trans
      ((Int.cast_smul_eq_zsmul ℤ n _).symm.trans hn))
    exact Fintype.linearIndependent_iff.1 hv (fun _ => n) (by simpa using h0) 0
  have h1 : ψ.lTensor k ((1 : k) ⊗ₜ[ℤ] (1 : ℤ)) = ψ.lTensor k 0 := by
    rw [map_zero, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply_one]
    exact hz'
  exact one_ne_zero (α := k) (by
    simpa using congrArg (TensorProduct.rid ℤ k)
      (Module.Flat.lTensor_preserves_injective_linearMap ψ hψ h1))

/-- **No homology of a framed link is zero.** -/
theorem IsKhRTwo.exists_space_ne_zero [Nontrivial k] (hA : A.IsKhRTwo) (K : SphereLink) :
    ∃ p, ∃ x : A.space K p, x ≠ 0 := by
  obtain ⟨g, D, F, K₁, hg, hF, hv, hmap⟩ := exists_isotopic_verticalMirror K
  obtain ⟨p, x, hx⟩ := hA.exists_space_ne_zero_of_isVerticalMirror ⟨D, F, hF⟩ hv
  exact ⟨p, (A.transport g (preserves_of_isotopicRefl hg) K K₁ hmap p).symm x,
    fun h => hx ((LinearEquiv.map_eq_zero_iff _).1 h)⟩

end Theory

end Lasagna

end
