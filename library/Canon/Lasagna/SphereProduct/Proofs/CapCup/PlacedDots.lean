/-
Reversed components of a cable with turned framing keep the dots.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FlippedDots
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FramedFlips
import Canon.Lasagna.SphereProduct.Proofs.CapCup.LikeAssembly
import Canon.Lasagna.SphereProduct.Proofs.CapCup.TurnedFraming
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.Isotopy

/-!
# Flips keep dots on turned framings

The isomorphisms that reverse components of a drawn link keep the dots on the vertical mirrors.  A
cylinder that turns the framing is the shell of a product, so it commutes with these isomorphisms,
and it keeps dots, too.  So the dots are kept on every mirror whose framing is joined to the
vertical one by transverse segments, as on the cables of a tube with turned discs.

## Main results

* `StatementNotions.flip_dotMap_of_turned`: flips keep dots on turned framings.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Module
open Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A drawn link has a vertical mirror. -/
theorem exists_verticalMirror (X : DrawnRecord) : ∃ K, IsVerticalMirror K X.link := by
  let M : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) X.frame.n :=
    { toLink := X.link.mirror
      framing := fun _ _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      contDiff_framing' := fun _ => contDiff_const
      periodic_framing' := fun _ _ => rfl
      not_tangent' := X.frame.isProjectionOf.mirror.vertical_ne_smul_deriv }
  obtain ⟨K, hK⟩ := exists_isSphereImage M
  refine ⟨K, ?_⟩
  simp only [IsSphereImage] at hK
  simp only [IsVerticalMirror, toSphere_velocity]
  exact hK

/-- Reversed components have the same points. -/
theorem carrier_flipRecord (X : DrawnRecord) (a : Fin X.frame.n → Bool) :
    (X.flipRecord a).link.carrier = X.link.carrier := by
  ext x
  constructor
  · intro h
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, Knot.Link.flip (a i) s, rfl⟩
  · intro h
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, Knot.Link.flip (a i) s,
      congrArg (X.link i) (Knot.Link.flip_flip _ _)⟩

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}

/-- **Flips keep dots on turned framings.**  Let isomorphisms reverse components of drawn links with
all framings and commute, up to signs, with the shells of cobordisms that have the same points.  If
transverse segments join the framings of two links to the vertical ones, the isomorphism between
their homologies carries the dot at a point to the dot at this point, up to a sign. -/
theorem flip_dotMap_of_turned (hA : A.IsKhRTwo)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
    {Θ : ∀ (X : DrawnRecord) (a : Fin X.frame.n → Bool) (K K' : SphereLink),
      IsFramedMirror K X.link → IsFramedMirror K' (X.flipRecord a).link →
        ((⨁ p, A.space K p) ≃ₗ[k] ⨁ p, A.space K' p)}
    (hΘ : ∀ (X Y : DrawnRecord) (a : Fin X.frame.n → Bool) (b : Fin Y.frame.n → Bool)
      (K M K' M' : SphereLink) (hK : IsFramedMirror K X.link) (hM : IsFramedMirror M Y.link)
      (hK' : IsFramedMirror K' (X.flipRecord a).link)
      (hM' : IsFramedMirror M' (Y.flipRecord b).link) (S : Knot.LinkCobordism X.link Y.link)
      (S' : Knot.LinkCobordism (X.flipRecord a).link (Y.flipRecord b).link)
      (E : Diagram (fun _ : Unit => K) M) (E' : Diagram (fun _ : Unit => K') M'),
      S'.carrier = S.carrier → E.IsShellOf S → E'.IsShellOf S' → ∃ s : k, (s = 1 ∨ s = -1) ∧
        ∀ v, A.totalMap E' (Θ X a K K' hK hK' v) = s • Θ Y b M M' hM hM' (A.totalMap E v))
    {X : DrawnRecord} {a : Fin X.frame.n → Bool} {K K' K₁ K₁' : SphereLink}
    (hK : IsFramedMirror K X.link) (hK' : IsFramedMirror K' (X.flipRecord a).link)
    (hK₁ : IsVerticalMirror K₁ X.link) (hK₁' : IsVerticalMirror K₁' (X.flipRecord a).link)
    (hseg : ∀ v ∈ K.framing, ∀ v' ∈ K₁.framing, ∀ u ∈ K.tangents, v.proj = u.proj →
      v'.proj = u.proj → ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
        (1 - s) • sphereVec v + s • sphereVec v' ≠ c • sphereVec u)
    (hseg' : ∀ v ∈ K'.framing, ∀ v' ∈ K₁'.framing, ∀ u ∈ K'.tangents, v.proj = u.proj →
      v'.proj = u.proj → ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
        (1 - s) • sphereVec v + s • sphereVec v' ≠ c • sphereVec u)
    {q : S3} (hq : q ∈ K.carrier) {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    {C : Diagram (fun _ : Unit => K) K} {C' : Diagram (fun _ : Unit => K') K'}
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p)
    (hb' : ∀ p ∈ closedBall (0 : E4) 1, (C'.ball ()).toFun p = r' • p)
    (hc : C.surface.carrier = K.cone r) (hc' : C'.surface.carrier = K'.cone r')
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    {F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'}
    (hF : C.IsDottedOn F) (hF' : C'.IsDottedOn F')
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q : E4))
    (h0' : ∃ t : ℝ, 0 < t ∧ (F'.ball none).toFun 0 = t • (q : E4)) :
    ∃ σ : k, (σ = 1 ∨ σ = -1) ∧ ∀ v, Θ X a K K' hK hK' (A.dotMap F x v) =
      σ • A.dotMap F' x (Θ X a K K' hK hK' v) := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hcar : ∀ {J J' : SphereLink}, J'.tangents = J.tangents → J'.carrier = J.carrier :=
    fun h => by rw [OrientedFramedLink.carrier, h]; rfl
  have hcone : ∀ {J J' : SphereLink}, J'.tangents = J.tangents → J'.cone (1 / 2) = J.cone (1 / 2) :=
    fun h => by
      ext y
      exact exists_congr fun p => by rw [hcar h]
  have ht : K₁.tangents = K.tangents := hK₁.1.trans hK.symm
  have ht' : K₁'.tangents = K'.tangents := hK₁'.1.trans hK'.symm
  obtain ⟨D, hD, hDb, hDc⟩ := exists_turnedFraming hA ht hseg
  obtain ⟨D', hD', hDb', hDc'⟩ := exists_turnedFraming hA ht' hseg'
  -- the turns are shells of products
  have hs : D.IsShellOf (Knot.LinkCobordism.cylinder X.link) :=
    ⟨hDb, hDc.trans ((hcone ht).symm.trans (shellPoint_image_cylinder hK₁).symm)⟩
  have hs' : D'.IsShellOf (Knot.LinkCobordism.cylinder (X.flipRecord a).link) :=
    ⟨hDb', hDc'.trans ((hcone ht').symm.trans (shellPoint_image_cylinder hK₁').symm)⟩
  have hcyl : (Knot.LinkCobordism.cylinder (X.flipRecord a).link).carrier =
      (Knot.LinkCobordism.cylinder X.link).carrier := by
    ext ⟨y, t⟩
    exact (Set.ext_iff.1 (carrier_flipRecord X a) y)
  obtain ⟨s, hs1, hsq⟩ := hΘ X X a a K K₁ K' K₁' hK hK₁.isFramedMirror hK' hK₁'.isFramedMirror _ _
    D D' hcyl hs hs'
  -- the dots of the vertical mirrors
  have hq₁ : q ∈ K₁.carrier := hcar ht ▸ hq
  have hK'K : K'.carrier = K.carrier := by
    have h1 : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
    have h : K₁'.cone (1 / 2) = K₁.cone (1 / 2) := by
      rw [← shellPoint_image_cylinder hK₁, ← shellPoint_image_cylinder hK₁',
        Knot.LinkCobordism.surface, hcyl]
      rfl
    rw [← hcar ht, ← hcar ht']
    ext p
    rw [← smul_mem_cone_iff one_half_pos h1 p, ← smul_mem_cone_iff one_half_pos h1 p, h]
  have hq' : q ∈ K'.carrier := hK'K ▸ hq
  have hq₁' : q ∈ K₁'.carrier := hcar ht' ▸ hq'
  obtain ⟨i, w, hw⟩ : ∃ i w, q = X.link.mirror.toSphere i w := by
    have h := hq₁
    rw [OrientedFramedLink.carrier, hK₁.1] at h
    obtain ⟨_, ⟨i, w, c, -, rfl⟩, rfl⟩ := h
    exact ⟨i, w, rfl⟩
  obtain ⟨C₁, F₁, hb₁, hc₁, hF₁, h₁⟩ := exists_dottedCylinder K₁ hq₁
  obtain ⟨C₁', F₁', hb₁', hc₁', hF₁', h₁'⟩ := exists_dottedCylinder K₁' hq₁'
  obtain ⟨σ, hσ, hflip⟩ := flip_dotMap hA hx hK₁ hK₁'
    (Θ X a K₁ K₁' hK₁.isFramedMirror hK₁'.isFramedMirror).toLinearMap
    (fun S S' E E' hcar hE hE' => hΘ X X a a K₁ K₁ K₁' K₁' _ _ _ _ S S' E E' hcar hE hE')
    h2 h2 hb₁ hb₁' hc₁ hc₁' hF₁ hF₁' i ⟨3 / 4, by norm_num, w, by rw [h₁, hw]⟩
    ⟨3 / 4, by norm_num, w, by rw [h₁', hw]⟩
  have e := totalMap_comp_dotMap_cone (hA.ignoresFraming K) (hA.ignoresFraming K₁) (hcar ht) h2 hDb
    hDc hq hr h2 hb hb₁ hc hc₁ hF hF₁ h0 ⟨3 / 4, by norm_num, h₁⟩ Even.zero x
  have e' := totalMap_comp_dotMap_cone (hA.ignoresFraming K') (hA.ignoresFraming K₁') (hcar ht') h2
    hDb' hDc' hq' hr' h2 hb' hb₁' hc' hc₁' hF' hF₁' h0' ⟨3 / 4, by norm_num, h₁'⟩ Even.zero x
  refine ⟨σ, hσ, fun v => hD'.1 ?_⟩
  have e₁ := LinearMap.congr_fun e v
  have e₂ := LinearMap.congr_fun e' (Θ X a K K' hK hK' v)
  have e₃ := hflip (A.totalMap D v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e₁ e₂ e₃
  rw [hsq, e₁, e₃, map_smul, e₂, hsq, map_smul, smul_comm]

end StatementNotions

end
