/-
Dehn fillings in the two parts of the library.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.SolidTorusSurgery
import Canon.Other.Proofs.Manifold.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing

/-!
# Dehn filling in the two parts of the library

`Manifold3.IsDehnFillingGluing` glues solid tori `D² × S¹` so that the meridian becomes a given
parametrised curve; `Canon.IsDehnFillingBy` glues solid tori `S¹ × D²` so that the meridian becomes
some curve of a given slope on a parametrised torus.  With the factors exchanged, a gluing of the
first kind is one of the second, and one of the second kind can be reparametrised, by an extension
over the solid torus, into one of the first with the linear curve of the slope.

## Main results

* `Manifold3.IsDehnFillingGluing.isDehnFillingBy`;
* `Canon.IsDehnFillingBy.exists_isDehnFillingGluing`.
-/

open Set Topology

noncomputable section

namespace Canon

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]

/-- The exchange of factors carries the boundary torus to the boundary torus. -/
theorem prodComm_image_boundary :
    Homeomorph.prodComm Circle ClosedDisc '' SolidTorus.boundary =
      {x : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} := by
  ext ⟨w, z⟩
  constructor
  · rintro ⟨-, ⟨t, rfl⟩, h⟩
    change ‖(w : ℂ)‖ = 1
    have hw : (w : ℂ) = t.2 := (congrArg (fun x : ClosedDisc × Circle => (x.1 : ℂ)) h).symm
    rw [hw]
    exact Circle.norm_coe t.2
  · intro hw
    exact ⟨(z, w), ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), rfl⟩, rfl⟩

/-- Solid tori glued along parametrised curves give a Dehn filling along the slopes of the
curves. -/
theorem _root_.Manifold3.IsDehnFillingGluing.isDehnFillingBy {j : M → N}
    {g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → N} {T : ι → Set M} {c : ι → Circle → M}
    (hg : Manifold3.IsDehnFillingGluing j g T c) {e : ι → Torus → M}
    (he : ∀ i, IsEmbedding (e i)) (hT : ∀ i, T i = range (e i)) {k : ι → Circle → Torus}
    (hc : ∀ i u, c i u = e i (k i u)) {s : ι → Slope}
    (hs : ∀ i, (s i).IsRepresentedBy (range (k i))) :
    IsDehnFillingBy e s j fun i => g i ∘ Homeomorph.prodComm Circle ClosedDisc := by
  obtain ⟨hj, hgc, hdisj, hcov, hinter, hbd, hmer⟩ := hg
  have hrange : ∀ i, range (g i ∘ Homeomorph.prodComm Circle ClosedDisc) = range (g i) :=
    fun i => (Homeomorph.prodComm Circle ClosedDisc).surjective.range_comp _
  have hb : ∀ i, (g i ∘ Homeomorph.prodComm Circle ClosedDisc) '' SolidTorus.boundary =
      j '' range (e i) := fun i => by
    rw [image_comp, prodComm_image_boundary, hbd i, hT i]
  refine
    { isEmbedding := he
      isClosedEmbedding := hj
      isClosedEmbedding_solidTorus := fun i =>
        (hgc i).comp (Homeomorph.prodComm Circle ClosedDisc).isClosedEmbedding
      disjoint := fun i l hil => by simpa only [Function.onFun, hrange] using hdisj i l hil
      union_eq_univ := by simpa only [hrange] using hcov
      inter_eq := fun i => by rw [hrange, hb, hinter i, hT i]
      image_torus := fun i => (hb i).symm
      meridian_slope := fun i => ?_ }
  convert hs i using 1
  ext t
  constructor
  · intro ht
    obtain ⟨⟨a, u⟩, htm, hu⟩ := ht
    obtain rfl : a = 1 := htm
    refine ⟨u, (he i).injective (hj.injective ?_)⟩
    rw [← hc i u, ← hmer i u]
    exact hu
  · rintro ⟨u, rfl⟩
    refine ⟨(1, u), rfl, ?_⟩
    change g i (Manifold3.solidTorusMeridian u) = j (e i (k i u))
    rw [hmer i u, hc i u]

/-- The solid tori of a Dehn filling can be reparametrised so that their meridians become the
linear curves of the slopes. -/
theorem IsDehnFillingBy.exists_isDehnFillingGluing {e : ι → Torus → M} {j : M → N}
    {h : ι → SolidTorus → N} {p q : ι → ℤ} {hpq : ∀ i, IsCoprime (p i) (q i)}
    (hf : IsDehnFillingBy e (fun i => Slope.ofCoprime (p i) (q i) (hpq i)) j h) :
    ∃ g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → N,
      Manifold3.IsDehnFillingGluing j g (fun i => range (e i))
        (fun i u => e i (torusCurve (p i) (q i) u)) := by
  have hpq' : ∀ i, ∃ a b : ℤ, a * p i + b * q i = 1 := hpq
  choose α β hαβ using hpq'
  obtain ⟨h', hf', hglue⟩ := hf.exists_gluing
    (fun i => linearGluing (p i) (q i) (α i) (β i) (hαβ i))
    fun i => isRepresentedBy_linearGluing (hαβ i) _
  set σ := (Homeomorph.prodComm Circle ClosedDisc).symm
  have hrange : ∀ i, range (h' i ∘ σ) = range (h' i) := fun i => σ.surjective.range_comp _
  have hb : ∀ i, (h' i ∘ σ) '' {x : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} =
      j '' range (e i) := fun i => by
    rw [hf'.image_torus i, ← prodComm_image_boundary, ← image_comp]
    rfl
  refine ⟨fun i => h' i ∘ σ, hf'.isClosedEmbedding,
    fun i => (hf'.isClosedEmbedding_solidTorus i).comp σ.isClosedEmbedding,
    fun i l hil => by simpa only [hrange, Function.onFun] using hf'.disjoint hil,
    by simpa only [hrange] using hf'.union_eq_univ,
    fun i => by rw [hrange, hf'.inter_eq i, hf'.image_torus i], hb, fun i u => ?_⟩
  refine (hglue i (1, u)).symm.trans (congrArg (j ∘ e i) ?_)
  simp [linearGluing, torusCurve]

/-- A curve `p μ + q λ` glued onto a meridian has coprime coefficients. -/
theorem _root_.Manifold3.IsDehnFillingGluing.isCoprime {j : M → N}
    {g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → N} {T : ι → Set M} {e : ι → Torus → M}
    {p q : ι → ℤ}
    (hg : Manifold3.IsDehnFillingGluing j g T (fun i u => e i (torusCurve (p i) (q i) u)))
    (i : ι) : IsCoprime (p i) (q i) := by
  obtain ⟨-, hgc, -, -, -, -, hmer⟩ := hg
  refine Manifold3.isCoprime_of_injective_zpow_zpow fun u v huv => ?_
  have h1 : torusCurve (p i) (q i) u = torusCurve (p i) (q i) v := by
    simp only [torusCurve, ContinuousMap.coe_mk]
    simp only [Prod.mk.injEq] at huv
    exact Prod.ext (by simp [huv]) (by simp [huv])
  have h2 := (hgc i).injective
    ((hmer i u).trans ((congrArg (j ∘ e i) h1).trans (hmer i v).symm))
  exact Subtype.ext (congrArg (fun x : Metric.closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h2)

end Canon
