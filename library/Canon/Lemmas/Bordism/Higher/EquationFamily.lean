import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Families of bordisms given by equations over another family

Let `M` be a family of bordisms in `ℝ^r` and read the position in `ℝ^r` of a point of `ℝ^r'` by a
linear map onto.  A set that near each of its points consists of the points over `M` which satisfy
some further equations, transversally to the vertical vectors, is a family of bordisms with the
same intervals.  Its vertical vectors are the solutions of the linearised equations.  So graphs,
fibre products of a family with fixed manifolds and preimages of regular values are families.

## Main definitions

* `HigherBord.HasEquationOver σ π N b x`: near `x` the set `N` is given over `σ` by `b` equations.
* `HigherBord.PBordSimplex.ofEquations`: the family.

## Main results

* `HigherBord.isSubmersiveOnAt_of_equation`: the local statement.
* `HigherBord.HasEquationOver.mem_verticalSpace_iff`: the vertical vectors.
-/

open scoped ContDiff Topology

namespace HigherBord

section Local

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {G : Type*} [AddCommGroup G] [Module ℝ G] {d d' b : ℕ} {M : Set E} {N : Set E'}
  {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {P : E' →L[ℝ] E} {H : E' → Fin b → ℝ} {x : E'}

/-- Near `x` let the set `N` consist of the points over `M` that satisfy `b` equations, whose
derivatives are independent on the vectors over tangent vectors of `M` killed by `p`.  When `p` is
submersive on `M` it is so on `N`, and the tangent vectors of `N` are the solutions of the
linearised equations over those of `M`. -/
theorem isSubmersiveOnAt_of_equation (hP : Function.Surjective P)
    (hH : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (hN : ∀ᶠ y in 𝓝 x, y ∈ N ↔ P y ∈ M ∧ H y = 0)
    (hd : d' + b + Module.finrank ℝ E = d + Module.finrank ℝ E')
    (htr : ∀ z, ∃ u, P u ∈ tangentSpace M (P x) ∧ p (P u) = 0 ∧ fderiv ℝ H x u = z)
    (hx : x ∈ N) (h : IsSubmersiveOnAt d M p T (P x)) :
    IsSubmersiveOnAt d' N (p ∘ₗ (P : E' →ₗ[ℝ] E)) T x ∧
      ∀ u, u ∈ tangentSpace N x ↔ P u ∈ tangentSpace M (P x) ∧ fderiv ℝ H x u = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hH.and hN)
  obtain ⟨H', hH', V, hV, hxV, hVO, hHV⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hOo hxO
    fun y hy => (hO y hy).1
  have hdH : fderiv ℝ H' x = fderiv ℝ H x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hxV) hHV)
  have hker : ∀ u, u ∈ tangentSpace M (P x) ↔ fderiv ℝ F (P x) u = 0 := fun u => by
    rw [tangentSpace_eq_ker hF hxM]
    rfl
  simp only [hker] at htr ⊢
  obtain ⟨hFs, hFd, W, hW, hxW, hMW⟩ := hF
  let e : ((Fin c → ℝ) × (Fin b → ℝ)) ≃L[ℝ] (Fin (c + b) → ℝ) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Fin c) (Fin b) ℝ ℝ).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)).toContinuousLinearEquiv
  let g : E' → Fin (c + b) → ℝ := fun y => e (F (P y), H' y)
  have hg : ContDiff ℝ ∞ g := e.contDiff.comp ((hFs.comp P.contDiff).prodMk hH')
  have hdg : ∀ u, fderiv ℝ g x u = e (fderiv ℝ F (P x) (P u), fderiv ℝ H x u) := fun u => by
    have h₁ : HasFDerivAt (fun y => F (P y)) ((fderiv ℝ F (P x)).comp P) x :=
      ((hFs.differentiable (by simp)) (P x)).hasFDerivAt.comp x P.hasFDerivAt
    have h₂ : HasFDerivAt H' (fderiv ℝ H' x) x := ((hH'.differentiable (by simp)) x).hasFDerivAt
    have h₃ : HasFDerivAt g _ x := e.hasFDerivAt.comp x (h₁.prodMk h₂)
    rw [h₃.fderiv, hdH]
    rfl
  have hg0 : ∀ u, fderiv ℝ g x u = 0 ↔ fderiv ℝ F (P x) (P u) = 0 ∧ fderiv ℝ H x u = 0 :=
    fun u => by
      rw [hdg, EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero]
  have hloc : IsLocalEquation N x g := by
    refine ⟨hg, fun y => ?_, V ∩ P ⁻¹' W, hV.inter (hW.preimage P.continuous), ⟨hxV, hxW⟩, ?_⟩
    · obtain ⟨u₀, hu₀⟩ := hFd (e.symm y).1
      obtain ⟨u₁, rfl⟩ := hP u₀
      obtain ⟨u₂, h₂, -, h₃⟩ := htr ((e.symm y).2 - fderiv ℝ H x u₁)
      refine ⟨u₁ + u₂, ?_⟩
      rw [hdg, map_add, map_add, map_add, hu₀, h₂, h₃, add_zero, add_sub_cancel]
      exact e.apply_symm_apply y
    · ext y
      refine and_congr_left fun hy => ?_
      rw [(hO y (hVO hy.1)).2, ← hHV y hy.1, Set.mem_preimage, Set.mem_singleton_iff,
        EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero]
      exact and_congr_left fun _ => ⟨fun h => (hMW.le ⟨h, hy.2⟩).1, fun h => (hMW.ge ⟨h, hy.2⟩).1⟩
  refine ⟨⟨hx, c + b, g, by omega, hloc, fun u hu => hmaps _ ((hg0 u).1 hu).1, fun w hw => ?_⟩,
    fun u => ?_⟩
  · obtain ⟨u₀, hu₀, hw₀⟩ := hT w hw
    obtain ⟨u₁, rfl⟩ := hP u₀
    obtain ⟨u₂, h₂, h₃, h₄⟩ := htr (-fderiv ℝ H x u₁)
    refine ⟨u₁ + u₂, (hg0 _).2 ⟨by rw [map_add, map_add, hu₀, h₂, add_zero],
      by rw [map_add, h₄, add_neg_cancel]⟩, ?_⟩
    change p (P (u₁ + u₂)) = w
    rw [map_add, map_add, h₃, add_zero, hw₀]
  · rw [tangentSpace_eq_ker hloc hx, LinearMap.mem_ker]
    exact hg0 u

end Local

section Family

variable {r r' n n' d l b : ℕ} {k : Fin d → ℕ} {σ : PBordSimplex r n d k l}
  {π : (Fin r' → ℝ) →L[ℝ] Fin r → ℝ} {N : Set (Total r' d l)}
  {H : Ambient r' d l → Fin b → ℝ} {x : Total r' d l}

/-- Near its point `x` the set `N` consists of the points over the family `σ` at which `H` vanishes,
with positions in `ℝ^r` read by `π`; the map `H` is smooth near `x` and its derivative is onto on
the vertical vectors over those of the family, also on those along which the cuts at the point are
constant. -/
structure HasEquationOver (σ : PBordSimplex r n d k l) (π : (Fin r' → ℝ) →L[ℝ] Fin r → ℝ)
    (N : Set (Total r' d l)) (H : Ambient r' d l → Fin b → ℝ) (x : Total r' d l) : Prop where
  /-- The equations are smooth. -/
  smooth : ∀ᶠ e in 𝓝 x.toAmbient, ContDiffAt ℝ ∞ H e
  /-- The set is given by the equations. -/
  mem_iff : ∀ᶠ z in 𝓝 x, z ∈ N ↔ (π z.1, z.2) ∈ σ.M ∧ H z.toAmbient = 0
  /-- The equations are transverse to the members of the family. -/
  transverse : ∀ w, ∃ u : (Fin r' → ℝ) × (Fin d → ℝ),
    (π u.1, u.2) ∈ verticalSpace σ.M (π x.1, x.2) ∧ fderiv ℝ H x.toAmbient (u.1, u.2, 0) = w
  /-- The equations are transverse to the members of the family along the cuts. -/
  cut : ∀ i j, (σ.I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (σ.I i).b j x.2.2 → ∀ w,
    ∃ u : (Fin r' → ℝ) × (Fin d → ℝ), (π u.1, u.2) ∈ verticalSpace σ.M (π x.1, x.2) ∧
      (∀ j', i ≤ j' → u.2 j' = 0) ∧ fderiv ℝ H x.toAmbient (u.1, u.2, 0) = w

namespace HasEquationOver

/-- The reading of positions on the space of a family with its times and parameters. -/
def ambientMap (d l : ℕ) (π : (Fin r' → ℝ) →L[ℝ] Fin r → ℝ) : Ambient r' d l →L[ℝ] Ambient r d l :=
  π.prodMap (ContinuousLinearMap.id ℝ _)

/-- Near the point the equations describe the set in the vector space around the family. -/
theorem eventually_mem_image (h : HasEquationOver σ π N H x) :
    ∀ᶠ e in 𝓝 x.toAmbient, e ∈ Total.toAmbient '' N ↔
      ambientMap d l π e ∈ Total.toAmbient '' σ.M ∧ H e = 0 := by
  filter_upwards [Total.eventually_forall_toAmbient_eq h.mem_iff] with e he
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h₁, h₂⟩ := (he z rfl).1 hz
    exact ⟨⟨_, h₁, rfl⟩, h₂⟩
  · rintro ⟨⟨y, hy, hye⟩, h₂⟩
    have hz : Total.toAmbient (e.1, y.2) = e :=
      Prod.ext rfl (congrArg (fun a : Ambient r d l => a.2) hye)
    refine ⟨(e.1, y.2), (he _ hz).2 ⟨?_, hz.symm ▸ h₂⟩, hz⟩
    rwa [show π e.1 = y.1 from (congrArg Prod.fst hye).symm]

/-- A projection that forgets positions is submersive on the set when it is so on the family and the
equations are transverse within its fibres; the tangent vectors solve the linearised equations. -/
theorem isSubmersiveOnAt (h : HasEquationOver σ π N H x) (hπ : Function.Surjective π)
    (hn : n' + b + r = n + r') (hx : x ∈ N) {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : Ambient r d l →ₗ[ℝ] G} {T : Submodule ℝ G}
    (hp : IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) p T
      (Total.toAmbient (π x.1, x.2)))
    (htr : ∀ w, ∃ u : (Fin r' → ℝ) × (Fin d → ℝ), (π u.1, u.2) ∈ verticalSpace σ.M (π x.1, x.2) ∧
      p (π u.1, u.2, 0) = 0 ∧ fderiv ℝ H x.toAmbient (u.1, u.2, 0) = w) :
    IsSubmersiveOnAt (n' + l) (Total.toAmbient '' N)
        (p ∘ₗ (ambientMap d l π : Ambient r' d l →ₗ[ℝ] Ambient r d l)) T x.toAmbient ∧
      ∀ u, u ∈ tangentSpace (Total.toAmbient '' N) x.toAmbient ↔
        ambientMap d l π u ∈ tangentSpace (Total.toAmbient '' σ.M)
          (ambientMap d l π x.toAmbient) ∧ fderiv ℝ H x.toAmbient u = 0 := by
  refine isSubmersiveOnAt_of_equation (P := ambientMap d l π) (fun e => ?_) h.smooth
    h.eventually_mem_image ?_ (fun w => ?_) ⟨x, hx, rfl⟩ hp
  · obtain ⟨v, hv⟩ := hπ e.1
    exact ⟨(v, e.2), Prod.ext hv rfl⟩
  · simp only [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  · obtain ⟨u, h₁, h₂, h₃⟩ := htr w
    exact ⟨(u.1, u.2, 0), h₁, h₂, h₃⟩

/-- The vertical vectors of the set are the solutions of the linearised equations over the vertical
vectors of the family. -/
theorem mem_verticalSpace_iff (h : HasEquationOver σ π N H x) (hπ : Function.Surjective π)
    (hn : n' + b + r = n + r') (hx : x ∈ N) (u : (Fin r' → ℝ) × (Fin d → ℝ)) :
    u ∈ verticalSpace N x ↔ (π u.1, u.2) ∈ verticalSpace σ.M (π x.1, x.2) ∧
      fderiv ℝ H x.toAmbient (u.1, u.2, 0) = 0 :=
  (h.isSubmersiveOnAt hπ hn hx (σ.submersion _ (h.mem_iff.self_of_nhds.1 hx).1)
    fun w => (h.transverse w).imp fun _ hu => ⟨hu.1, rfl, hu.2⟩).2 (u.1, u.2, 0)

end HasEquationOver

/-- The family of bordisms given by equations over another family. -/
def PBordSimplex.ofEquations (σ : PBordSimplex r n d k l) {π : (Fin r' → ℝ) →L[ℝ] Fin r → ℝ}
    (hπ : Function.Surjective π) (hn : n' + b + r = n + r') (N : Set (Total r' d l))
    (hb : Bornology.IsBounded (Prod.fst '' N))
    (hc : ∀ x ∈ closure N, x.2 ∈ boxFamily σ.I → x ∈ N)
    (h : ∀ x ∈ N, ∃ H : Ambient r' d l → Fin b → ℝ, HasEquationOver σ π N H x) :
    PBordSimplex r' n' d k l where
  I := σ.I
  M := N
  subset_box x hx :=
    let ⟨_, hH⟩ := h x hx
    σ.subset_box _ (hH.mem_iff.self_of_nhds.1 hx).1
  isBounded := hb
  isClosed := hc
  proper K hK hKc := isCompact_inter_preimage_of_isBounded hb hc hK hKc
  submersion x hx := by
    obtain ⟨H, hH⟩ := h x hx
    exact (hH.isSubmersiveOnAt hπ hn hx (σ.submersion _ (hH.mem_iff.self_of_nhds.1 hx).1)
      fun w => (hH.transverse w).imp fun u hu => ⟨hu.1, rfl, hu.2⟩).1
  cut_submersive i j x hx h₁ h₂ := by
    obtain ⟨H, hH⟩ := h x hx
    exact (hH.isSubmersiveOnAt hπ hn hx
      (σ.cut_submersive i j _ (hH.mem_iff.self_of_nhds.1 hx).1 h₁ h₂)
      fun w => (hH.cut i j h₁ h₂ w).imp fun u hu =>
        ⟨hu.1, Prod.ext (funext fun j' => hu.2.1 j'.1 j'.2) rfl, hu.2.2⟩).1

end Family

end HigherBord
