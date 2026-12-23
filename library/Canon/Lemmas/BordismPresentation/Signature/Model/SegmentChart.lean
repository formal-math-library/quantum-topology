/-
Bounding 3-manifolds which are products of a segment with a bounding surface.
-/
import Canon.Lemmas.Bordism.ProductLines
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing
import Mathlib.Topology.TietzeExtension

/-!
# Segment charts of bounding 3-manifolds

A map defined on the three pieces of a closed-up surface which agrees on the seams is one map.
When the bounding 3-manifold of a 1-morphism is a product `[0, 1] × F` over the bounding surface
of its source, with the lines of its surface on the segments, a map of surfaces which follows the
lines extends over the bounding 3-manifolds: the segment coordinate extends by Tietze's theorem
and the other coordinate is the projection.

## Main definitions

* `BordismPresentation.Signature.HasSegments h φ L`.

## Main results

* `BordismPresentation.Signature.exists_surfaceMap`: three maps are one.
* `HasSegments.extendsOverBounding`: maps along the lines extend.
* `hasSegments_of_isProductOver`, `HasSegments.comp`: products and their composites.
-/

open scoped Manifold ContDiff
open Set Function Topology BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {A B : Obj} {f g : Hom A B}

/-- Maps of the three pieces of a closed-up surface which agree on the seams are one map. -/
theorem exists_surfaceMap (f : Hom A B) {T : Type*} [TopologicalSpace T]
    {φI : A.bounding.carrier → T} {φS : f.bordism.carrier → T}
    {φO : B.bounding.reverse.carrier → T} (hI : Continuous φI) (hS : Continuous φS)
    (hO : Continuous φO) (hIS : ∀ y, φI (A.bounding.outEnd y) = φS (f.bordism.inEnd y))
    (hOS : ∀ y, φO (B.bounding.outEnd y) = φS (f.bordism.outEnd y)) :
    ∃ φ : f.closed.carrier → T, Continuous φ ∧ (∀ p, φ (f.inclIn p) = φI p) ∧
      (∀ p, φ (f.inclBordism p) = φS p) ∧ ∀ p, φ (f.inclOut p) = φO p := by
  obtain ⟨G, a₁, a₂, c, hG, hC, eI, eS⟩ := f.isClosedUp
  obtain ⟨u, hu, u₁, u₂⟩ := exists_continuous_of_images
    (hG.continuous_left.isClosedEmbedding hG.injective_left)
    (hG.continuous_right.isClosedEmbedding hG.injective_right) continuous_id
    (fun x => hG.range_union.ge (mem_univ x)) hI hS fun a b hab => by
      obtain ⟨y, rfl, rfl⟩ := (hG.eq_iff a b).1 hab
      exact hIS y
  obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
  obtain ⟨w, hw, w₁, w₂⟩ := exists_continuous_of_images
    (hC.continuous_left.isClosedEmbedding hC.injective_left)
    (hC.continuous_right.isClosedEmbedding hC.injective_right) continuous_id
    (fun x => hC.range_union.ge (mem_univ x)) hu hO fun a b hab => by
      obtain ⟨y, rfl, rfl⟩ := (hC.eq_iff a b).1 hab
      have h := he (Manifold.halfLineMk 0, y)
        (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε y)
      exact (u₂ _ _ h.symm).trans (hOS y).symm
  refine ⟨w, hw, fun p => (w₁ _ _ (congrFun eI p)).trans (u₁ _ p rfl),
    fun p => (w₁ _ _ (congrFun eS p)).trans (u₂ _ p rfl), fun p => w₂ _ p rfl⟩

/-- The bounding 3-manifold of a 1-morphism contains its closed-up surface as a closed subset. -/
theorem isClosedEmbedding_homBoundaryIncl (f : Hom A B) : IsClosedEmbedding f.boundaryIncl :=
  f.continuous_incl.2.isClosedEmbedding fun _ _ h =>
    congrArg Prod.snd (f.bounding.injective_targetCollar h)

/-- A map of surfaces extends over bounding 3-manifolds when that of the target is a product
`[0, 1] × F` and that of the source maps to `F` compatibly on the boundary. -/
theorem exists_boundingMap_of_projection {F : Type*} [TopologicalSpace F]
    (e : Icc (0 : ℝ) 1 × F ≃ₜ g.bounding.carrier) {π : f.bounding.carrier → F} (hπ : Continuous π)
    {ψ : f.bordism.carrier → g.bordism.carrier} (hψ : Continuous ψ)
    (hin : ∀ y, ψ (f.bordism.inEnd y) = g.bordism.inEnd y)
    (hout : ∀ y, ψ (f.bordism.outEnd y) = g.bordism.outEnd y)
    (pI : ∀ p, π (f.boundaryIncl (f.inclIn p)) = (e.symm (g.boundaryIncl (g.inclIn p))).2)
    (pS : ∀ q, π (f.boundaryIncl (f.inclBordism q)) =
      (e.symm (g.boundaryIncl (g.inclBordism (ψ q)))).2)
    (pO : ∀ p, π (f.boundaryIncl (f.inclOut p)) = (e.symm (g.boundaryIncl (g.inclOut p))).2) :
    ∃ Φ : f.bounding.carrier → g.bounding.carrier, Continuous Φ ∧
      (∀ p, Φ (f.boundaryIncl (f.inclIn p)) = g.boundaryIncl (g.inclIn p)) ∧
      (∀ p, Φ (f.boundaryIncl (f.inclBordism p)) = g.boundaryIncl (g.inclBordism (ψ p))) ∧
      ∀ p, Φ (f.boundaryIncl (f.inclOut p)) = g.boundaryIncl (g.inclOut p) := by
  obtain ⟨⟨cS, cI, cO⟩, cb⟩ := g.continuous_incl
  obtain ⟨T, hT, tI, tS, tO⟩ := exists_surfaceMap f (cb.comp cI) (cb.comp (cS.comp hψ))
    (cb.comp cO) (fun y => by simp only [comp_apply, hin, g.inclIn_outEnd])
    fun y => by
      simp only [comp_apply, hout]
      exact congrArg g.boundaryIncl (g.inclOut_outEnd y)
  obtain ⟨w, hw, hwe⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
    ⟨fun s => ((e.symm (T s)).1 : ℝ),
      continuous_subtype_val.comp (continuous_fst.comp (e.symm.continuous.comp hT))⟩
    (t := Icc (0 : ℝ) 1) (fun s => (e.symm (T s)).1.2) (nonempty_Icc.2 zero_le_one)
    (isClosedEmbedding_homBoundaryIncl f)
  refine ⟨fun z => e (⟨w z, hw z⟩, π z),
    e.continuous.comp ((w.continuous.subtype_mk hw).prodMk hπ), ?_⟩
  have key : ∀ s, π (f.boundaryIncl s) = (e.symm (T s)).2 →
      e (⟨w (f.boundaryIncl s), hw _⟩, π (f.boundaryIncl s)) = T s := fun s hs => by
    rw [show (⟨w (f.boundaryIncl s), hw _⟩ : Icc (0 : ℝ) 1) = (e.symm (T s)).1 from
      Subtype.ext (congrFun hwe s), hs]
    exact e.apply_symm_apply _
  exact ⟨fun p => (key _ ((pI p).trans (by rw [tI]; rfl))).trans (tI p),
    fun p => (key _ ((pS p).trans (by rw [tS]; rfl))).trans (tS p),
    fun p => (key _ ((pO p).trans (by rw [tO]; rfl))).trans (tO p)⟩

/-- The bounding 3-manifold of `h` is the product of a segment with that of `A`, the ends being
matched by `φ`; the line through a point of the surface of `h` lies on its segment, and every
line runs from an incoming to an outgoing point. -/
def HasSegments (h : Hom A B) (φ : A.bounding.carrier → B.bounding.carrier)
    (L : h.bordism.carrier → A.manifold.carrier ⊕ B.manifold.carrier → Prop) : Prop :=
  ∃ e : Icc (0 : ℝ) 1 × A.bounding.carrier ≃ₜ h.bounding.carrier,
    (∀ p, e (0, p) = h.boundaryIncl (h.inclIn p)) ∧
    (∀ p, e (1, p) = h.boundaryIncl (h.inclOut (φ p))) ∧ Surjective φ ∧
    ((∀ q, ∃ x, L q (Sum.inl x)) ∧ ∀ y, ∃ q x, L q (Sum.inl x) ∧ L q (Sum.inr y)) ∧
    (∀ q x, L q (Sum.inl x) →
      ∃ u, e (u, A.bounding.outEnd x) = h.boundaryIncl (h.inclBordism q)) ∧
    ∀ q y, L q (Sum.inr y) →
      ∃ u p, e (u, p) = h.boundaryIncl (h.inclBordism q) ∧ φ p = B.bounding.outEnd y

/-- **A map which follows the lines extends**: if both bounding 3-manifolds are products of a
segment with that of the source over the same matching of the ends, a diffeomorphism of the
surfaces which follows the lines extends over them. -/
theorem HasSegments.extendsOverBounding {φ : A.bounding.carrier → B.bounding.carrier}
    {L : f.bordism.carrier → A.manifold.carrier ⊕ B.manifold.carrier → Prop}
    {L' : g.bordism.carrier → A.manifold.carrier ⊕ B.manifold.carrier → Prop}
    (hf : HasSegments f φ L) (hg : HasSegments g φ L') {ψ : f.bordism.carrier → g.bordism.carrier}
    (hψ : Continuous ψ) (hbij : Bijective ψ)
    (hin : ∀ y, ψ (f.bordism.inEnd y) = g.bordism.inEnd y)
    (hout : ∀ y, ψ (f.bordism.outEnd y) = g.bordism.outEnd y)
    (hL : IsLineMap L L' ψ) : ExtendsOverBounding (f := f) (g := g) ψ := by
  obtain ⟨e, e₀, e₁, hφ, ⟨hcov, -⟩, hseg, -⟩ := hf
  obtain ⟨e', e₀', e₁', -, -, hseg', -⟩ := hg
  set χ := (hψ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hbij))
  have cI : ∀ p, (e.symm (f.boundaryIncl (f.inclIn p))).2 =
      (e'.symm (g.boundaryIncl (g.inclIn p))).2 := fun p => by
    rw [← e₀, ← e₀']
    simp
  have cO : ∀ p, (e.symm (f.boundaryIncl (f.inclOut p))).2 =
      (e'.symm (g.boundaryIncl (g.inclOut p))).2 := fun p => by
    obtain ⟨p, rfl⟩ := hφ p
    rw [← e₁, ← e₁']
    simp
  have cS : ∀ q, (e.symm (f.boundaryIncl (f.inclBordism q))).2 =
      (e'.symm (g.boundaryIncl (g.inclBordism (ψ q)))).2 := fun q => by
    obtain ⟨x, hx⟩ := hcov q
    obtain ⟨u, hu⟩ := hseg q x hx
    obtain ⟨u', hu'⟩ := hseg' _ x (hL q _ hx)
    rw [← hu, ← hu']
    simp
  refine ⟨exists_boundingMap_of_projection e' (continuous_snd.comp e.symm.continuous) hψ hin hout
    cI cS cO, ?_⟩
  obtain ⟨Φ, hΦ, hi, hs, ho⟩ := exists_boundingMap_of_projection e
    (continuous_snd.comp e'.symm.continuous) (ψ := χ.symm) χ.symm.continuous
    (fun y => χ.symm_apply_eq.2 (hin y).symm) (fun y => χ.symm_apply_eq.2 (hout y).symm)
    (fun p => (cI p).symm) (fun q => ((cS (χ.symm q)).trans
      (congrArg (fun z => (e'.symm (g.boundaryIncl (g.inclBordism z))).2)
        (χ.apply_symm_apply q))).symm) fun p => (cO p).symm
  exact ⟨Φ, hΦ, hi, fun p => (hs (ψ p)).trans
    (congrArg (fun z => f.boundaryIncl (f.inclBordism z)) (χ.symm_apply_apply p)), ho⟩

/-- The bounding surface of the target of a segment chart is matched continuously and
injectively. -/
theorem HasSegments.continuous_injective {h : Hom A B}
    {φ : A.bounding.carrier → B.bounding.carrier}
    {L : h.bordism.carrier → A.manifold.carrier ⊕ B.manifold.carrier → Prop}
    (hh : HasSegments h φ L) : Continuous φ ∧ Injective φ := by
  obtain ⟨e, -, e₁, -⟩ := hh
  obtain ⟨⟨-, -, cO⟩, cb⟩ := h.continuous_incl
  obtain ⟨G, a₁, a₂, c, -, hC, -, -⟩ := h.isClosedUp
  have hemb : IsClosedEmbedding (h.boundaryIncl ∘ h.inclOut) :=
    (isClosedEmbedding_homBoundaryIncl h).comp (cO.isClosedEmbedding hC.injective_right)
  refine ⟨hemb.isInducing.continuous_iff.2 ?_, fun p p' hp => ?_⟩
  · exact (e.continuous.comp (continuous_const.prodMk continuous_id)).congr e₁
  · exact (Prod.ext_iff.1 (e.injective ((e₁ p).trans
      ((congrArg (fun q => h.boundaryIncl (h.inclOut q)) hp).trans (e₁ p').symm)))).2

/-- The segments of a product surface are the lines of a product. -/
theorem hasSegments_of_isProduct {h : Hom A B} {φ : A.bounding.carrier → B.bounding.carrier}
    (hφ : Surjective φ) (e : Icc (0 : ℝ) 1 × A.bounding.carrier ≃ₜ h.bounding.carrier)
    (e₀ : ∀ p, e (0, p) = h.boundaryIncl (h.inclIn p))
    (e₁ : ∀ p, e (1, p) = h.boundaryIncl (h.inclOut (φ p))) {k : A.manifold.carrier →
        B.manifold.carrier}
    {c : (Icc (0 : ℝ) 1 × A.manifold.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯
      h.bordism.carrier}
    (hc : IsProduct h.bordism k c)
    (hseg : ∀ u x, ∃ v, e (v, A.bounding.outEnd x) = h.boundaryIncl (h.inclBordism (c (u, x)))) :
    HasSegments h φ (productLines (S := h.bordism)) := by
  refine ⟨e, e₀, e₁, hφ, ⟨fun q => ?_, fun y => ?_⟩, fun q x hq => ?_, fun q y hq => ?_⟩
  · obtain ⟨⟨u, x⟩, rfl⟩ := c.surjective q
    exact ⟨x, (hc.productLines_inl_iff u x x).2 rfl⟩
  · obtain ⟨x, rfl⟩ := (productChart_bijective hc.collars_eq.1 hc.collars_eq.2).2 y
    exact ⟨c (0, x), x, (hc.productLines_inl_iff _ _ _).2 rfl,
      (hc.productLines_inr_iff _ _ _).2 rfl⟩
  · obtain ⟨⟨u, x'⟩, rfl⟩ := c.surjective q
    obtain rfl := (hc.productLines_inl_iff u x' x).1 hq
    exact hseg u x
  · obtain ⟨⟨u, x⟩, rfl⟩ := c.surjective q
    obtain rfl := (hc.productLines_inr_iff u x y).1 hq
    obtain ⟨v, hv⟩ := hseg u x
    refine ⟨v, _, hv, ?_⟩
    obtain ⟨v₁, hv₁⟩ := hseg 1 x
    have hone : c (1, x) = h.bordism.outEnd (k x) :=
      (hc.2.2 (Manifold.halfLineMk 0) x 1 (by simp [Manifold.halfLineMk])).symm
    obtain ⟨p, hp⟩ := hφ (B.bounding.outEnd (k x))
    rw [hone, ← h.inclOut_outEnd, ← hp, ← e₁] at hv₁
    exact (congrArg φ (Prod.ext_iff.1 (e.injective hv₁)).2).trans hp

/-- A product 1-morphism has segments. -/
theorem hasSegments_of_isProductOver {h : Hom A B} {φ : A.bounding.carrier → B.bounding.carrier}
    (hp : h.IsProductOver φ) (hφ : Surjective φ) :
    HasSegments h φ (productLines (S := h.bordism)) := by
  obtain ⟨k, c, e, hc, -, e₀, e₁, hs⟩ := hp
  exact hasSegments_of_isProduct hφ e e₀ e₁ hc fun u x => ⟨u, hs u x⟩

/-- **A composite of segment charts is a segment chart** for the composite lines. -/
theorem HasSegments.comp {C : Obj} {f : Hom A B} {g : Hom B C} {h : Hom A C}
    {φ : A.bounding.carrier → B.bounding.carrier} {φ' : B.bounding.carrier → C.bounding.carrier}
    {L : f.bordism.carrier → A.manifold.carrier ⊕ B.manifold.carrier → Prop}
    {L' : g.bordism.carrier → B.manifold.carrier ⊕ C.manifold.carrier → Prop}
    (hf : HasSegments f φ L) (hg : HasSegments g φ' L')
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hh : f.IsGluing g h a₁ a₂ k₁ k₂)
    {L'' : h.bordism.carrier → A.manifold.carrier ⊕ C.manifold.carrier → Prop}
    (hl : ∀ r x, L'' r (Sum.inl x) ↔ (∃ p, r = a₁ p ∧ L p (Sum.inl x)) ∨
      ∃ q y, r = a₂ q ∧ L' q (Sum.inl y) ∧ ∃ p, L p (Sum.inl x) ∧ L p (Sum.inr y))
    (hr : ∀ r z, L'' r (Sum.inr z) ↔ (∃ q, r = a₂ q ∧ L' q (Sum.inr z)) ∨
      ∃ p y, r = a₁ p ∧ L p (Sum.inr y) ∧ ∃ q, L' q (Sum.inl y) ∧ L' q (Sum.inr z)) :
    HasSegments h (φ' ∘ φ) L'' := by
  obtain ⟨hφ, hφi⟩ := hf.continuous_injective
  obtain ⟨-, hφ'i⟩ := hg.continuous_injective
  obtain ⟨e, e₀, e₁, hφs, ⟨hcov, hend⟩, hsl, hsr⟩ := hf
  obtain ⟨e', e₀', e₁', hφ's, ⟨hcov', hend'⟩, hsl', hsr'⟩ := hg
  obtain ⟨hG, ⟨⟨ck₁, ck₂⟩, ⟨ik₁, ik₂⟩, ⟨kcov, keq⟩, -⟩, hI, hS, hS', hO⟩ := hh
  have glue : ∀ p, k₁ (f.boundaryIncl (f.inclOut p)) = k₂ (g.boundaryIncl (g.inclIn p)) := fun p =>
    (keq _ _).2 ⟨p, rfl, rfl⟩
  -- the two halves of the segment
  set lo : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun u => projIcc 0 1 zero_le_one (2 * u)
  set hi : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun u => projIcc 0 1 zero_le_one (2 * u - 1)
  set m : Icc (0 : ℝ) 1 × A.bounding.carrier → h.bounding.carrier := fun q =>
    if (q.1 : ℝ) ≤ 1 / 2 then k₁ (e (lo q.1, q.2)) else k₂ (e' (hi q.1, φ q.2))
  have loc : Continuous lo := continuous_projIcc.comp (by fun_prop)
  have hic : Continuous hi := continuous_projIcc.comp (by fun_prop)
  have half : ∀ u : Icc (0 : ℝ) 1, (u : ℝ) = 1 / 2 → lo u = 1 ∧ hi u = 0 := fun u hu => by
    constructor <;> ext <;> simp [lo, hi, hu, projIcc]
  have mc : Continuous m := Continuous.if_le
    (ck₁.comp (e.continuous.comp ((loc.comp continuous_fst).prodMk continuous_snd)))
    (ck₂.comp (e'.continuous.comp ((hic.comp continuous_fst).prodMk (hφ.comp continuous_snd))))
    (continuous_subtype_val.comp continuous_fst) continuous_const fun q hq => by
      simp only [(half q.1 hq).1, (half q.1 hq).2]
      exact (congrArg k₁ (e₁ q.2)).trans ((glue _).trans (congrArg k₂ (e₀' _).symm))
  -- the first and the second half of a segment
  have atlo : ∀ (v : Icc (0 : ℝ) 1) p, ∃ u, m (u, p) = k₁ (e (v, p)) := fun v p => by
    refine ⟨⟨v / 2, by linarith [v.2.1], by linarith [v.2.2]⟩, ?_⟩
    have hv : lo ⟨(v : ℝ) / 2, by linarith [v.2.1], by linarith [v.2.2]⟩ = v := by
      refine (congrArg (projIcc (0 : ℝ) 1 zero_le_one) (?_ : _ = (v : ℝ))).trans
        (projIcc_val _ v)
      ring
    simp only [m]
    rw [if_pos (by linarith [v.2.2]), hv]
  have athi : ∀ (v : Icc (0 : ℝ) 1) p, ∃ u, m (u, p) = k₂ (e' (v, φ p)) := fun v p => by
    rcases eq_or_ne v 0 with rfl | hv0
    · obtain ⟨u, hu⟩ := atlo 1 p
      exact ⟨u, hu.trans ((congrArg k₁ (e₁ p)).trans
        ((glue _).trans (congrArg k₂ (e₀' _).symm)))⟩
    have hpos : (0 : ℝ) < v := lt_of_le_of_ne v.2.1 fun h => hv0 (Subtype.ext h.symm)
    refine ⟨⟨(1 + v) / 2, by linarith [v.2.1], by linarith [v.2.2]⟩, ?_⟩
    have hv : hi ⟨(1 + (v : ℝ)) / 2, by linarith [v.2.1], by linarith [v.2.2]⟩ = v := by
      refine (congrArg (projIcc (0 : ℝ) 1 zero_le_one) (?_ : _ = (v : ℝ))).trans
        (projIcc_val _ v)
      ring
    simp only [m]
    rw [if_neg (by linarith), hv]
  have hsurj : Surjective m := fun z => by
    rcases kcov.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨⟨v, p⟩, rfl⟩ := e.surjective a
      obtain ⟨u, hu⟩ := atlo v p
      exact ⟨_, hu⟩
    · obtain ⟨⟨v, q⟩, rfl⟩ := e'.surjective b
      obtain ⟨p, rfl⟩ := hφs q
      obtain ⟨u, hu⟩ := athi v p
      exact ⟨_, hu⟩
  have hinj : Injective m := by
    have mixed : ∀ (u u' : Icc (0 : ℝ) 1) p p', ¬ ((u' : ℝ) ≤ 1 / 2) →
        k₁ (e (lo u, p)) ≠ k₂ (e' (hi u', φ p')) := fun u u' p p' hu' he => by
      obtain ⟨r, -, hr⟩ := (keq _ _).1 he
      have h0 : hi u' = 0 := (Prod.ext_iff.1 (e'.injective (hr.trans (e₀' r).symm))).1
      have h1 := congrArg Subtype.val h0
      simp only [hi, coe_projIcc, Icc.coe_zero] at h1
      have := u'.2.2
      rw [min_eq_right (by linarith), max_eq_right (by linarith)] at h1
      linarith
    rintro ⟨u, p⟩ ⟨u', p'⟩ hm
    simp only [m] at hm
    split_ifs at hm with hu hu' hu'
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (e.injective (ik₁ hm))
      have h2 := congrArg Subtype.val h1
      simp only [lo, coe_projIcc] at h2
      rw [min_eq_right (by linarith [hu]), max_eq_right (by linarith [u.2.1]),
        min_eq_right (by linarith [hu']), max_eq_right (by linarith [u'.2.1])] at h2
      exact Prod.ext (Subtype.ext (by linarith)) rfl
    · exact absurd hm (mixed u u' p p' hu')
    · exact absurd hm.symm (mixed u' u p' p hu)
    · obtain ⟨h1, hp⟩ := Prod.ext_iff.1 (e'.injective (ik₂ hm))
      obtain rfl := hφi hp
      have h2 := congrArg Subtype.val h1
      simp only [hi, coe_projIcc] at h2
      rw [min_eq_right (by linarith [u.2.2]), max_eq_right (by linarith [not_le.1 hu]),
        min_eq_right (by linarith [u'.2.2]), max_eq_right (by linarith [not_le.1 hu'])] at h2
      exact Prod.ext (Subtype.ext (by linarith)) rfl
  refine ⟨mc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective m ⟨hinj, hsurj⟩), fun p => ?_,
    fun p => ?_, hφ's.comp hφs, ⟨fun r => ?_, fun z => ?_⟩, fun r x hx => ?_, fun r z hz => ?_⟩
  · show m (0, p) = _
    have h0 : lo 0 = 0 := by simp [lo]
    simp only [m]
    rw [if_pos (by norm_num), h0, e₀]
    exact (hI p).symm
  · show m (1, p) = _
    have h1 : hi 1 = 1 := by ext; simp [hi, projIcc]; norm_num
    simp only [m]
    rw [if_neg (by norm_num), h1, e₁']
    exact (hO _).symm
  · rcases hG.range_union.ge (mem_univ r) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨x, hx⟩ := hcov p
      exact ⟨x, (hl _ x).2 (Or.inl ⟨p, rfl, hx⟩)⟩
    · obtain ⟨y, hy⟩ := hcov' q
      obtain ⟨p, x, hx, hy'⟩ := hend y
      exact ⟨x, (hl _ x).2 (Or.inr ⟨q, y, rfl, hy, p, hx, hy'⟩)⟩
  · obtain ⟨q, y, hy, hz⟩ := hend' z
    obtain ⟨p, x, hx, hy'⟩ := hend y
    exact ⟨a₂ q, x, (hl _ x).2 (Or.inr ⟨q, y, rfl, hy, p, hx, hy'⟩),
      (hr _ z).2 (Or.inl ⟨q, rfl, hz⟩)⟩
  · show ∃ u, m (u, _) = _
    rcases (hl r x).1 hx with ⟨p, rfl, hp⟩ | ⟨q, y, rfl, hq, p, hp, hp'⟩
    · obtain ⟨v, hv⟩ := hsl p x hp
      obtain ⟨u, hu⟩ := atlo v (A.bounding.outEnd x)
      exact ⟨u, hu.trans ((congrArg k₁ hv).trans (hS p).symm)⟩
    · obtain ⟨v, hv⟩ := hsl' q y hq
      obtain ⟨v₁, hv₁⟩ := hsl p x hp
      obtain ⟨v₂, p₂, hv₂, hp₂⟩ := hsr p y hp'
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (e.injective (hv₂.trans hv₁.symm))
      obtain ⟨u, hu⟩ := athi v (A.bounding.outEnd x)
      exact ⟨u, hu.trans ((congrArg k₂ (by rw [hp₂]; exact hv)).trans (hS' q).symm)⟩
  · show ∃ u p, m (u, p) = _ ∧ _
    rcases (hr r z).1 hz with ⟨q, rfl, hq⟩ | ⟨p, y, rfl, hp, q, hq, hq'⟩
    · obtain ⟨v, p', hv, hp'⟩ := hsr' q z hq
      obtain ⟨p, rfl⟩ := hφs p'
      obtain ⟨u, hu⟩ := athi v p
      exact ⟨u, p, hu.trans ((congrArg k₂ hv).trans (hS' q).symm), hp'⟩
    · obtain ⟨v, p₁, hv, hp₁⟩ := hsr p y hp
      obtain ⟨v₁, hv₁⟩ := hsl' q y hq
      obtain ⟨v₂, p₂, hv₂, hp₂⟩ := hsr' q z hq'
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (e'.injective (hv₂.trans hv₁.symm))
      obtain ⟨u, hu⟩ := atlo v p₁
      exact ⟨u, p₁, hu.trans ((congrArg k₁ hv).trans (hS p).symm),
        (congrArg φ' hp₁).trans hp₂⟩

end BordismPresentation.Signature

end
